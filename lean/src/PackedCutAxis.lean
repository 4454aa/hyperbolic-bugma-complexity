import PackedCutHeadingBridge
import PackedGapActual
import PackedAtCenterPrefix
namespace HyperbolicBugma.PackedCutAxis
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox
open HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.StripCrossingView
open HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.PackedLabels
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.PackedCutLabels
open HyperbolicBugma.PackedCutLookup HyperbolicBugma.PackedNoncutNoTags HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.PackedGapLabels HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedReadyPose
open HyperbolicBugma.PackedStartPose HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.PackedCutReadyBridge
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.FermiMacroFrames HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.CarrierActions HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore
open HyperbolicBugma.PackedPrefixPose HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames HyperbolicBugma.PackedAtlasValidity
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily fullG nativePoses cutLocal sourceFrames lockFrames crossFrames

open HyperbolicBugma.PackedCutHeadingBridge HyperbolicBugma.NativeGapAudit HyperbolicBugma.PackedGapAudit
open HyperbolicBugma.GuardedScan HyperbolicBugma.PackedAtCenterPrefix

theorem native_side_blocked {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4):
    let fs:=packedAtlas G hI B
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) fs
    let q:=(nativePoses lock)[i.val]!.1
    let h:=(nativePoses lock)[i.val]!.2
    step (fullG fs) (f q) ((h+1)%4)=none ∧ step (fullG fs) (f q) ((h+3)%4)=none:=by
  dsimp only
  let ts:=packedAtlas G hI B
  have Hrow:(fullG ts).rows=(fromFrames ts).rows:=full_rows _
  have E:=packed_protected_embed G hFar hI B hp hr
  cases lock
  · unfold sourceFrames at E ⊢
    unfold nativePoses
    have Ex:ProtectedEmbed (queryChart S p) crossFrames ts (fun q=>q∈crossQList19):=E
    have H:=gap_global_steps cross_gap_straight (cross_step_match19 Ex Hrow) i.isLt (show 0<3 by decide)
    rw [(gap_straight cross_gap_straight i.isLt (show 0<3 by decide)).1] at H
    exact H.2.2
  · unfold sourceFrames at E ⊢
    unfold nativePoses
    have Ex:ProtectedEmbed (queryChart S p) lockFrames ts (fun q=>q∈lockQList19):=E
    have H:=gap_global_steps lock_gap_straight (lock_step_match19 Ex Hrow) i.isLt (show 0<3 by decide)
    rw [(gap_straight lock_gap_straight i.isLt (show 0<3 by decide)).1] at H
    exact H.2.2

theorem prefix16_cut_center : ∀ lock:Bool,∀ i:Fin 4,(prefixFrame lock (cutIndex lock i) 16).c0=(cutLocal lock i).c0:=by native_decide

theorem cut_axis_ready {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} {lock:Bool} (hp:P∈sites hI B) (hr:siteRole hI B P=roleOf lock) (i:Fin 4)
    {e eh v vh:Nat} {stocks:Nat→Stock} {s:State}
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock (cutIndex lock i) 16).c0)):
    ∀ p h:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock (cutIndex lock i) 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock (cutIndex lock i) 16)) k→
      s.cells[s.player]!.h=h→h=k.val∨h=(k.val+2)%4:=by
  intro p h k Hidx Hpose Hh
  obtain ⟨q,hq,a,ah,Hs,Hq,C,Hfree,Hfree'⟩:=make_at H
  have hqp:q=p:=Option.some.inj (Hq.symm.trans Hidx)
  have Hhh:hq=h:=by rw [C.player,C.hero] at Hh;exact Hh
  let f:=ProtectedEmbed.slot (queryChart S P) (sourceFrames lock) (packedAtlas G hI B)
  rw [prefix16_cut_center] at Hidx
  have HE:p=f (nativePoses lock)[i.val]!.1:=Option.some.inj (Hidx.symm.trans (cut_slot_index G hFar hI B hp hr i))
  rw [HE] at Hpose
  have Hnative:=native_inward_heading G hFar hI B hp hr i Hpose
  have Hblocked:=native_side_blocked G hFar hI B hp hr i
  dsimp only at Hblocked
  have hqh:h<4:=by rw [←Hhh];exact C.headingBound
  have hstep:=C.stepAhead
  rw [hqp,HE,Hhh] at hstep
  by_cases hn : h=k.val∨h=(k.val+2)%4
  · exact hn
  · exfalso
    have Hcases:h=((k.val+2)%4+1)%4∨h=((k.val+2)%4+3)%4:=by omega
    rw [Hnative] at Hcases
    rcases Hcases with heq|heq
    · rw [heq,Hblocked.1] at hstep; exact Option.noConfusion hstep
    · rw [heq,Hblocked.2] at hstep; exact Option.noConfusion hstep

theorem prefix_enter_heading {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} {lock:Bool} (hp:P∈sites hI B) (hr:siteRole hI B P=roleOf lock) (i:Fin 4)
    {p:Nat} {k:Fin 4} {t:State}
    (Hidx:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock (cutIndex lock i) 16).c0)=some p)
    (Hpose:poseFrame (packedAtlas G hI B) p
      (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock (cutIndex lock i) 16)) k)
    (Hh:t.cells[t.player]!.h=(k.val+2)%4):
    t.cells[t.player]!.h=(nativePoses lock)[i.val]!.2:=by
  rw [prefix16_cut_center] at Hidx
  have HE:=Option.some.inj (Hidx.symm.trans (cut_slot_index G hFar hI B hp hr i))
  rw [HE] at Hpose
  exact Hh.trans (native_inward_heading G hFar hI B hp hr i Hpose)

#print axioms cut_axis_ready
#print axioms prefix_enter_heading
end HyperbolicBugma.PackedCutAxis
