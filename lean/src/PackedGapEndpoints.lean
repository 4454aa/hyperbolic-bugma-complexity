import PackedGapLabels
import PackedGapActual
namespace HyperbolicBugma.PackedGapEndpoints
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
open HyperbolicBugma.PackedGapLabels HyperbolicBugma.PackedGapActual HyperbolicBugma.PackedGapModule
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeFourPointGap
open HyperbolicBugma.NativeGapReverse HyperbolicBugma.PackedTagGeometry
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords siteTags cutTags cutLocal lockFrames crossFrames sourceFrames

theorem cutIndex_involutive : ∀ lock:Bool,∀ i:Fin 4,cutIndex lock (cutIndex lock i)=i:=by native_decide

theorem prefix19_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) {i:Fin 4} {z:Node}
    (Hz:sideLabel hI B p (cutSector lock i)=some z):
    (shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 19).c0,z)∈labelRecords G hI B:=by
  have hlen:=prefix_len19 lock i
  have hm:prefixFrame lock i 19∈(allPrefixFrames lock i).drop 19:=by
    have hpos:0<((allPrefixFrames lock i).drop 19).length:=by rw [List.length_drop];omega
    have he:((allPrefixFrames lock i).drop 19)[0]=prefixFrame lock i 19:=by
      rw [List.getElem_drop]
      unfold allPrefixFrames
      rw [List.getElem_map,List.getElem_range]
    rw [←he];exact List.getElem_mem _
  have htag:(shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 19).c0,z)∈prefixTags (S:=S) hI B p lock:=by
    unfold prefixTags
    apply List.mem_flatMap.mpr
    refine ⟨i,(by decide : ∀ d:Fin 4,d∈List.finRange 4) i,?_⟩
    unfold tagFrames
    rw [Hz]
    exact List.mem_map.mpr ⟨_,hm,rfl⟩
  unfold labelRecords
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  unfold siteTags
  rw [hr]
  cases lock <;> exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr htag)))

theorem both_gap_endpoints {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) {z:Node}
    (Hz:sideLabel hI B p (cutSector lock (cutIndex lock i))=some z):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    (∀ d,nodeAt G hI B (point f (gapOf lock) i 0) d=some z) ∧
    ∃ b,(∀ d,nodeAt G hI B (point f (gapOf lock) i 3) d=some b) ∧
    (∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨z,st⟩ ⟨b,st⟩) ∧
    (∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨b,st⟩ ⟨z,st⟩):=by
  intro f
  have h0:∀ d,nodeAt G hI B (point f (gapOf lock) i 0) d=some z:=by
    intro d
    have hq:=gap_slot_center G hFar hI B hp hr i 0
    have hcenter:(packedAtlas G hI B)[point f (gapOf lock) i 0]!.c0=(chartFrame S p (cutLocal lock i)).c0:=by
      change (packedAtlas G hI B)[point f (gapOf lock) i 0]!.c0=shift (macroFrame p.1 (S.row p.2)) (cutLocal lock i).c0
      rw [native_cut_prefix_match]
      exact hq.2
    exact cut_index_lookup G hI B hp hr Hz hq.1 hcenter
  refine ⟨h0,?_⟩
  have hq:=gap_slot_center G hFar hI B hp hr i 3
  have ht:((packedAtlas G hI B)[point f (gapOf lock) i 3]!.c0,z)∈labelRecords G hI B:=by
    have he:(packedAtlas G hI B)[point f (gapOf lock) i 3]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock i) 19).c0:=hq.2
    rw [he]
    exact prefix19_tag G hI B hp hr Hz
  obtain ⟨b,hb⟩:=tag_lookup_exists G hI B hq.1 ht
  refine ⟨b,hb,?_,?_⟩
  · intro st
    exact tagged_contact_reach G hFar hI B ht (nodeAt_record G hI B (hb 0)).2 (Or.inl rfl) st
  · intro st
    exact tagged_contact_reach G hFar hI B (nodeAt_record G hI B (hb 0)).2 ht (Or.inl rfl) st

end HyperbolicBugma.PackedGapEndpoints
