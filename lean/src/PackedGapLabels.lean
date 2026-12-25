import PackedGapAudit
import PackedCutLookup
import TaggedNeutral
namespace HyperbolicBugma.PackedGapLabels
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGapAudit
open HyperbolicBugma.PackedNoncutNoTags HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedCutLookup
open HyperbolicBugma.SampleMargins HyperbolicBugma.NativePrefixFrames HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripStockCore HyperbolicBugma.TaggedNeutral
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RouteContraction
open HyperbolicBugma.LocalGeometry
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.StripRoutes
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords siteTags lockFrames crossFrames sourceFrames cutLocal lockQList19 crossQList19

theorem gap_query (lock:Bool) (i k:Fin 4):
    (gapOf lock i.val k.val).1<(sourceFrames lock).size ∧ queryLocal lock (sourceFrames lock)[(gapOf lock i.val k.val).1]!.c0:=by
  obtain ⟨hb,hq⟩:=gap_in_query lock i k
  refine ⟨hb,?_⟩
  rw [List.contains_iff_mem] at hq
  unfold queryLocal lockQ19 crossQ19
  cases lock <;> simpa only [Bool.false_eq_true,if_false,if_true] using hq

theorem lookup_heading {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (q h h':Nat):
    nodeAt G hI B q h=nodeAt G hI B q h':=rfl

theorem tag_lookup_exists {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {q:Nat} (hq:q<(packedAtlas G hI B).size) {z:Node} (ht:((packedAtlas G hI B)[q]!.c0,z)∈labelRecords G hI B):
    ∃ y,∀ d,nodeAt G hI B q d=some y:=by
  unfold nodeAt
  rw [if_pos hq]
  cases he:(labelRecords G hI B).find? (fun r=>r.1==(packedAtlas G hI B)[q]!.c0) with
  | none=>have hh:=List.find?_eq_none.mp he _ ht; simp at hh
  | some r=>exact ⟨r.2,fun _=>rfl⟩

theorem gap_slot_center {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i k:Fin 4):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    let q:=(gapOf lock i.val k.val).1
    f q<(packedAtlas G hI B).size ∧ (packedAtlas G hI B)[f q]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock i) (k.val+16)).c0:=by
  obtain ⟨hb,hq⟩:=gap_query lock i k
  obtain ⟨hbe,he⟩:=(packed_protected_embed G hFar hI B hp hr).frame hb hq
  refine ⟨hbe,?_⟩
  rw [he,(queryChart S p).center,gap_prefix]
  rfl

theorem gap_middle_none {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i k:Fin 4) (hk:k.val=1∨k.val=2):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    ∀ d,nodeAt G hI B (f (gapOf lock i.val k.val).1) d=none:=by
  intro f d
  cases he:nodeAt G hI B (f (gapOf lock i.val k.val).1) d with
  | none=>rfl
  | some z=>
    have htag:=(nodeAt_record G hI B he).2
    obtain ⟨hb,hq⟩:=gap_query lock i k
    have hh:=(packed_protected_embed G hFar hI B hp hr).frame hb hq
    rw [hh.2,(queryChart S p).center] at htag
    exact False.elim (noncut_native_no_tags G hFar hI B hr (gap_mid_active lock i k (by omega)) (gap_not_cut lock i k hk) z htag)

end HyperbolicBugma.PackedGapLabels
