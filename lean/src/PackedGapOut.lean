import PackedGapActual
namespace HyperbolicBugma.PackedGapOut
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGapAudit
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedGapVacant HyperbolicBugma.PackedGapDataGeneric
open HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeGapReverse HyperbolicBugma.NativeGapBall HyperbolicBugma.NativeFourPointGap
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedGoalLocal HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.StripStockCore HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.RouteContraction HyperbolicBugma.NetworkBoardRep HyperbolicBugma.GlobalNoError
open HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore HyperbolicBugma.RegionalSnapshot HyperbolicBugma.BoardTransport
open HyperbolicBugma.CarrierActions HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.GuardedScan HyperbolicBugma.HaloTransport HyperbolicBugma.FourPointGap HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.PackedGapModule
set_option maxHeartbeats 200000
set_option maxRecDepth 10000


attribute [local irreducible] packedAtlas lockFrames crossFrames lockR19 crossR19 longGeometry crossingGeometry fullG

theorem generic_out {g G:Geometry} {R:Nat→Bool} {poses:List (Nat×Nat)} {gap:Nat→Nat→Nat×Nat} {f:Nat→Nat}
    (i:Fin 4) (H:gapStraightCheck g R poses gap=true) (M:StepMatch (fun q=>R q=true) f g G) (Hhead:gapHeadCheck gap=true):
    step G (point f gap i 0) ((heading gap i 0+2)%4)=some (point f gap i 1,(heading gap i 1+2)%4) ∧ heading gap i 0<4:=
  ⟨(gap_global_steps H M i.isLt (show 0<3 by decide)).1,gap_head_of_check Hhead i 0⟩

theorem gap_out {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) (backwards:Bool):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    let gap:=gapDir lock backwards
    step (fullG (packedAtlas G hI B)) (point f gap i 0) ((heading gap i 0+2)%4)=some (point f gap i 1,(heading gap i 1+2)%4) ∧ heading gap i 0<4:=by
  intro f gap
  let ts:=packedAtlas G hI B
  have E:=packed_protected_embed G hFar hI B hp hr
  have Hrow:(fullG ts).rows=(fromFrames ts).rows:=full_rows _
  cases lock <;> cases backwards
  · have Ex:ProtectedEmbed (queryChart S p) crossFrames ts (fun q=>q∈crossQList19):=E
    exact generic_out i cross_gap_straight (cross_step_match19 Ex Hrow) cross_gap_head
  · have Ex:ProtectedEmbed (queryChart S p) crossFrames ts (fun q=>q∈crossQList19):=E
    exact generic_out i cross_gap_reverse_check (reverse_step_match Ex crossing_actual_rows Hrow cross_reverse_guard cross_reverse_bound) cross_reverse_head
  · have Ex:ProtectedEmbed (queryChart S p) lockFrames ts (fun q=>q∈lockQList19):=E
    exact generic_out i lock_gap_straight (lock_step_match19 Ex Hrow) lock_gap_head
  · have Ex:ProtectedEmbed (queryChart S p) lockFrames ts (fun q=>q∈lockQList19):=E
    exact generic_out i lock_gap_reverse_check (reverse_step_match Ex lock_actual_rows Hrow lock_reverse_guard lock_reverse_bound) lock_reverse_head

end HyperbolicBugma.PackedGapOut
