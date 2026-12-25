import PackedGapModule
import PackedInitialRep
namespace HyperbolicBugma.PackedGapActual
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
set_option maxHeartbeats 500000
attribute [local irreducible] packedAtlas lockFrames crossFrames lockR19 crossR19 longGeometry crossingGeometry nodeAt lockFamily fullG

open HyperbolicBugma.PackedGapModule

theorem packed_gap_module {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) (backwards:Bool)
    {e eh v vh:Nat} {s:State} {c:Config Stock} {b:Node}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hg:∀ j<(packedAtlas G hI B).size,gramValid (packedAtlas G hI B)[j]! =true)
    (Hd:∀ j<(packedAtlas G hI B).size,det (packedAtlas G hI B)[j]! =Phi.one)
    (laws:StepLaws (fullG (packedAtlas G hI B)))
    (Hgoal:∀ stocks,(∀ j,stocks j∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (H0:∀ d,nodeAt G hI B (point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 0) d=some c.pos)
    (H1:∀ d,nodeAt G hI B (point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 1) d=none)
    (H2:∀ d,nodeAt G hI B (point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 2) d=none)
    (H3:∀ d,nodeAt G hI B (point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 3) d=some b)
    (Hlink:∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨c.pos,st⟩ ⟨b,st⟩)
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hp:s.player=point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 0):
    ∃ rev:Bool,s.cells[s.player]!.h=(heading (gapDir lock backwards) i 0+(if rev then 2 else 0))%4 ∧
      SafeModule actualLongContract B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
      (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh) s c (!rev):=by
  let ts:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  have E:=packed_protected_embed G hFar hI B hp hr
  have Hsize:L.size=(fullG ts).rows.size:=HyperbolicBugma.PackedStartPose.packed_layout_size G hFar hI B
  have Hrow:(fullG ts).rows=(fromFrames ts).rows:=full_rows _
  cases lock <;> cases backwards
  · have Ex:ProtectedEmbed (queryChart S p) crossFrames ts (fun q=>q∈crossQList19):=E
    apply gap_module_generic B i Ex cross_gap_straight (cross_step_match19 Ex Hrow) cross_gap_distinct cross_gap_head cross_gap_ball Hg Hd laws Hsize Hgoal _ H0 H1 H2 H3 Hlink Hrep Hp
    intro stocks hi q hq hq' _
    exact native_safe_vacant G hFar hI B hp hr hq hq' (fun hx=>False.elim ((by decide : false ≠ true) hx)) hi he hv
  · have Ex:ProtectedEmbed (queryChart S p) crossFrames ts (fun q=>q∈crossQList19):=E
    apply gap_module_generic B i Ex cross_gap_reverse_check (reverse_step_match Ex crossing_actual_rows Hrow cross_reverse_guard cross_reverse_bound) cross_reverse_distinct cross_reverse_head cross_reverse_ball Hg Hd laws Hsize Hgoal _ H0 H1 H2 H3 Hlink Hrep Hp
    intro stocks hi q hq hq' _
    exact native_safe_vacant G hFar hI B hp hr hq hq' (fun hx=>False.elim ((by decide : false ≠ true) hx)) hi he hv
  · have Ex:ProtectedEmbed (queryChart S p) lockFrames ts (fun q=>q∈lockQList19):=E
    apply gap_module_generic B i Ex lock_gap_straight (lock_step_match19 Ex Hrow) lock_gap_distinct lock_gap_head lock_gap_ball Hg Hd laws Hsize Hgoal _ H0 H1 H2 H3 Hlink Hrep Hp
    intro stocks hi q hq hq' hs
    have hsmall:255≤q:=by unfold lockGapSafe at hs; simp only [Bool.and_eq_true,decide_eq_true_eq] at hs; exact hs.1.1
    exact native_safe_vacant G hFar hI B hp hr hq hq' (fun _=>hsmall) hi he hv
  · have Ex:ProtectedEmbed (queryChart S p) lockFrames ts (fun q=>q∈lockQList19):=E
    apply gap_module_generic B i Ex lock_gap_reverse_check (reverse_step_match Ex lock_actual_rows Hrow lock_reverse_guard lock_reverse_bound) lock_reverse_distinct lock_reverse_head lock_reverse_ball Hg Hd laws Hsize Hgoal _ H0 H1 H2 H3 Hlink Hrep Hp
    intro stocks hi q hq hq' hs
    have hsmall:255≤q:=by unfold lockGapSafe at hs; simp only [Bool.and_eq_true,decide_eq_true_eq] at hs; exact hs.1.1
    exact native_safe_vacant G hFar hI B hp hr hq hq' (fun _=>hsmall) hi he hv

#print axioms packed_gap_module
end HyperbolicBugma.PackedGapActual
