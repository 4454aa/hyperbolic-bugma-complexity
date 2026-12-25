import PackedGapLabels
import PackedGapModule
import PackedCutDispatch
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedGapAudit HyperbolicBugma.PackedGapLabels HyperbolicBugma.PackedGapModule
open HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeGapReverse HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FourPointGap
open HyperbolicBugma.NativeFourPointGap
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFrames crossFrames

theorem gap_slot_eq {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (j k:Fin 4)
    {a:Nat} (ha:a<(packedAtlas G hI B).size)
    (H:(packedAtlas G hI B)[a]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) (k.val+16)).c0):
    a=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (gapOf lock j.val k.val).1:=by
  have K:=gap_slot_center G hFar hI B hp hr j k
  have Hnd:((packedAtlas G hI B).toList.map Frame.c0).Nodup:=by
    unfold packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  exact array_center_inj Hnd ha K.1 (H.trans K.2.symm)

theorem gap_forward_slots {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (j:Fin 4) {a b:Nat}
    (ha:a<(packedAtlas G hI B).size) (hb:b<(packedAtlas G hI B).size)
    (Ha:(packedAtlas G hI B)[a]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 16).c0)
    (Hb:(packedAtlas G hI B)[b]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 17).c0):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    a=point f (gapDir lock false) j 0 ∧ b=point f (gapDir lock false) j 1:=by
  exact ⟨gap_slot_eq G hFar hI B hp hr j 0 ha Ha,gap_slot_eq G hFar hI B hp hr j 1 hb Hb⟩

theorem gap_reverse_slots {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (j:Fin 4) {a b:Nat}
    (ha:a<(packedAtlas G hI B).size) (hb:b<(packedAtlas G hI B).size)
    (Ha:(packedAtlas G hI B)[a]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 19).c0)
    (Hb:(packedAtlas G hI B)[b]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 18).c0):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    a=point f (gapDir lock true) j 0 ∧ b=point f (gapDir lock true) j 1:=by
  exact ⟨gap_slot_eq G hFar hI B hp hr j 3 ha Ha,gap_slot_eq G hFar hI B hp hr j 2 hb Hb⟩
#print axioms gap_forward_slots
#print axioms gap_reverse_slots
end HyperbolicBugma.PackedReduction
