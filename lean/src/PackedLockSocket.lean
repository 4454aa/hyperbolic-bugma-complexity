import PackedCutSocketTravel
import PackedEndpointTransfer
import PackedCutDispatch
import PackedNativeTravel
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutSocketTravel HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedOpenClassification
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.LockedInventory HyperbolicBugma.Periodic
open HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedNativeTravel
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG siteRole

theorem lock_socket_transfer {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (HaxisAll:∀ P, P∈sites hI B→siteRole hI B P=.lock→∀ i:Fin 4,∀ s:State,
      AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
        (shift (macroFrame P.1 (S.row P.2)) (prefixFrame true i 16).c0)→
      ∀ p h:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame true i 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame true i 16)) k→
      s.cells[s.player]!.h=h→h=k.val∨h=(k.val+2)%4):
    ∀ p:Port,siteRole hI B (socketSite B (.device p))=.lock→
      (∀ s,ready G hFar hI B e eh v vh s (.device p) stocks→
        ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B (.device p)) (cutSector true p.side)) ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
      (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B (.device p)) (cutSector true p.side))→
        ∃ t n,ready G hFar hI B e eh v vh t (.device p) stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  intro p hr
  let P:=socketSite B (.device p)
  obtain ⟨j,hj,heq⟩:=lock_role_exists hI B hr
  have hP:P∈sites hI B:=by
    change socketSite B (.device p)∈sites hI B
    rw [heq]
    exact lockSite_mem hI B hj
  have hng:P≠socketSite B .goal:=non_goal_native hI B (lock:=true) hr
  have heqCenter:readyCenter S hI B (.device p)=shift (macroFrame P.1 (S.row P.2)) (prefixFrame true p.side 16).c0:=by
    change shift (macroFrame P.1 (S.row P.2)) (if siteRole hI B (socketSite B (.device p))=.lock then (cutLocal true p.side).c0 else unitK)=_
    rw [if_pos hr,native_cut_prefix_match]
    rfl
  have hw:=stationary_well (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
  constructor
  · intro s Hs
    unfold ready at Hs
    rw [heqCenter] at Hs
    exact cut_to_socket G hFar hI B hP (lock:=true) hr p.side hng Hw hw Hgoal he hv Hs (HaxisAll P hP hr p.side s Hs)
  · intro s Hs
    obtain ⟨t,n,_,_,Ht,Hp,_,_,_⟩:=socket_to_cut G hFar hI B hP (lock:=true) hr p.side hng Hw hw Hgoal he hv Hs
    refine ⟨t,n,?_,Hp⟩
    unfold ready
    rw [heqCenter]
    exact Ht
#print axioms lock_socket_transfer
end HyperbolicBugma.PackedReduction
