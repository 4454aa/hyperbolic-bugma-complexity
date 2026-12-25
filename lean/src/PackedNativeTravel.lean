import PackedCutSocketTravel
import GoalSiteFacts
import PackedCleanAt
import PackedGapEndpoints
namespace HyperbolicBugma.PackedNativeTravel
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripStockCore
open HyperbolicBugma.LongLock HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.SampleMargins HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.FermiGridSides
open HyperbolicBugma.LockedInventory HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas HyperbolicBugma.GramInverse
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.CarrierActions HyperbolicBugma.Segments
open HyperbolicBugma.LocalGeometry HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedAtCenterTransport
open HyperbolicBugma.PackedPrefixStraight HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedPrefixPath
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CompleteCutArms HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedSiteOrientation HyperbolicBugma.StraightCarrierLift HyperbolicBugma.StraightCarrierBackward
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.WideOrientationLift HyperbolicBugma.CarrierProjection
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.Periodic HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.PackedSiteWideRoute HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedAtCenterEnter
open HyperbolicBugma.PackedAtCenterPrefix
open HyperbolicBugma.CutArmRay
open HyperbolicBugma.PackedAtCenterArm
open HyperbolicBugma.PackedCutSocketTravel HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.PackedGapEndpoints HyperbolicBugma.PackedLabels HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.CutEndpointBridge
set_option maxHeartbeats 250000
attribute [local irreducible] packedAtlas lockFamily fullG lockFrames crossFrames

abbrev NativeAt {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (e eh v vh:Nat) (stocks:Nat→Stock)
    (p:Point) (lock:Bool) (i:Fin 4) (s:State):Prop:=
  AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
    (shift (macroFrame p.1 (S.row p.2)) (cutLocal lock i).c0)

def NativeAxis {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (P:Point) (lock:Bool) (i:Fin 4) (s:State):Prop:=
  ∀ p h:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock (cutIndex lock i) 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock (cutIndex lock i) 16)) k→
      s.cells[s.player]!.h=h→h=k.val∨h=(k.val+2)%4

def NativeHeading {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (P:Point) (lock:Bool) (i:Fin 4):Prop:=
  ∀ p:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock (cutIndex lock i) 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock (cutIndex lock i) 16)) k→
      (k.val+2)%4=(nativePoses lock)[i.val]!.2

theorem non_goal_native {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hr:siteRole hI B p=roleOf lock):p≠socketSite B .goal:=by
  intro h;subst p
  rw [HyperbolicBugma.GoalSiteFacts.goal_site_plain hI B] at hr
  cases lock <;> contradiction

theorem native_exit {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ j,stocks j∈inventory)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {s:State} (H:NativeAt G hFar hI B e eh v vh stocks p lock i s) (Haxis:NativeAxis G hI B p lock i s):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (socketCell G p (cutSector lock (cutIndex lock i)))∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  unfold NativeAt at H
  rw [native_cut_prefix_match] at H
  exact cut_to_socket G hFar hI B hp hr (cutIndex lock i) (non_goal_native hI B hr) Hw (stationary_well _ _ _ _ _ _ _) Hgoal he hv H Haxis

theorem native_enter {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ j,stocks j∈inventory)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {s:State} (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G p (cutSector lock (cutIndex lock i))))
    (Hheading:NativeHeading G hI B p lock i):
    ∃ t n,NativeAt G hFar hI B e eh v vh stocks p lock i t∧t.cells[t.player]!.h=(nativePoses lock)[i.val]!.2∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨t,n,j,k,Ht,Hpath,Hidx,Hpose,Hhead⟩:=socket_to_cut G hFar hI B hp hr (cutIndex lock i) (non_goal_native hI B hr) Hw (stationary_well _ _ _ _ _ _ _) Hgoal he hv H
  refine ⟨t,n,?_,Hhead.trans (Hheading j k Hidx Hpose),Hpath⟩
  unfold NativeAt
  rwa [native_cut_prefix_match]

end HyperbolicBugma.PackedNativeTravel
