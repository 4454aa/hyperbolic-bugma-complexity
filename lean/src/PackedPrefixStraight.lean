import PackedPrefixPose
import PackedPrefixVacant
import StraightCarrierLift
namespace HyperbolicBugma.PackedPrefixStraight
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.LongLock
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLabels HyperbolicBugma.PackedAllTagStockGap
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.LockedInventory HyperbolicBugma.ModuleTailFacts HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.LocalGeometry HyperbolicBugma.FermiMacroFrames HyperbolicBugma.AtlasRegionRecords HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedPrefixPath HyperbolicBugma.CompleteCutArms HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedPrefixVacant HyperbolicBugma.StraightCarrierLift
open HyperbolicBugma.HaloTransport HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.Periodic
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

theorem straight_family {ts:Array Frame} {stock:Nat→Option Entity} {e v L:Nat}
    (idx:Fin L→Nat) (head:Fin L→Fin 4)
    (Hstep:∀ (j:Nat) (hj:j+1<L),step (fullG ts) (idx ⟨j,by omega⟩) (head ⟨j,by omega⟩).val=
        some (idx ⟨j+1,hj⟩,(head ⟨j+1,hj⟩).val))
    (Hvac:∀ j:Fin L,16≤j.val→∀ q,InBall ts (idx j) q→Vacant (fullG ts) stock e v q)
    {j n:Nat} (hj:16≤j) (hL:j+n<L):
    ClearStraight ts stock e v (idx ⟨j,by omega⟩,(head ⟨j,by omega⟩).val)
      (idx ⟨j+n,hL⟩,(head ⟨j+n,hL⟩).val) n :=by
  induction n generalizing j with
  | zero=>exact ClearStraight.nil _ (head ⟨j,by omega⟩).isLt (Hvac ⟨j,by omega⟩ hj)
  | succ n ih=>
    have hnext:j+1<L:=by omega
    have Htail:=ih (j:=j+1) (by omega) (by omega)
    have he:(⟨j+1+n,by omega⟩:Fin L)=⟨j+(n+1),hL⟩:=Fin.ext (by change j+1+n=j+(n+1);omega)
    rw [he] at Htail
    exact ClearStraight.cons (head ⟨j,by omega⟩).isLt (Hvac ⟨j,by omega⟩ hj) (Hstep j hnext) Htail

theorem packed_prefix_straight_family {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) {lock:Bool} (hr:siteRole hI B P=roleOf lock) (i:Fin 4)
    {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory)
    {e eh v vh:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    let fs:=packedAtlas G hI B
    let T:=macroFrame P.1 (S.row P.2)
    let st:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
    ∃ idx:Fin (cutPrefix lock i).length→Nat,∃ head:Fin (cutPrefix lock i).length→Fin 4,
      (∀ j,(fromFrames fs).index.get? (shift T (prefixFrame lock i j.val).c0)=some (idx j))∧
      (∀ j,poseFrame fs (idx j) (compose T (outwardFrame lock i j.val)) (head j))∧
      (∀ (j:Nat) (hj:j+1<(cutPrefix lock i).length),
        step (fullG fs) (idx ⟨j,by omega⟩) (head ⟨j,by omega⟩).val=
          some (idx ⟨j+1,hj⟩,(head ⟨j+1,hj⟩).val))∧
      (∀ j n (hj:16≤j) (hL:j+n<(cutPrefix lock i).length),
        ClearStraight fs st e v (idx ⟨j,by omega⟩,(head ⟨j,by omega⟩).val)
          (idx ⟨j+n,hL⟩,(head ⟨j+n,hL⟩).val) n):=by
  dsimp only
  obtain ⟨idx,head,Hidx,Hpose,Hstep⟩:=prefix_pose_family G hI B hP hr i
  refine ⟨idx,head,Hidx,Hpose,Hstep,?_⟩
  intro j n hj hL
  apply straight_family idx head Hstep _ hj hL
  intro k hk q hq
  exact prefix_ball_vacant G hFar hI B hr i k.isLt hk Hw (Hidx k) hq he hv

end HyperbolicBugma.PackedPrefixStraight
