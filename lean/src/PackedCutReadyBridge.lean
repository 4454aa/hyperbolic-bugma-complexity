import PackedReadyPose
import PackedGapLabels
import PackedCutExact
import PackedInitialRep
import PackedSeedAlgorithm
namespace HyperbolicBugma.PackedCutReadyBridge
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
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
open HyperbolicBugma.PackedStartPose HyperbolicBugma.PackedReduction HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.FermiMacroFrames HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.CarrierActions HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore
set_option maxHeartbeats 200000
set_option maxRecDepth 5000
attribute [local irreducible] packedAtlas lockFamily fullG nativePoses cutLocal sourceFrames lockFrames crossFrames

theorem cut_slot_index {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4):
    let fs:=packedAtlas G hI B
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) fs
    (fromFrames fs).index.get? (shift (macroFrame p.1 (S.row p.2)) (cutLocal lock i).c0)=
      some (f (nativePoses lock)[i.val]!.1):=by
  dsimp only
  let fs:=packedAtlas G hI B
  let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) fs
  let j:Nat:=(nativePoses lock)[i.val]!.1
  have hqj:j<(sourceFrames lock).size∧queryLocal lock (sourceFrames lock)[j]!.c0:=by
    unfold j nativePoses
    exact local_cut_index (lock:=lock) (i:=i)
  have E:=packed_protected_embed G hFar hI B hp hr
  obtain ⟨hh,Hframe⟩:=E.frame hqj.1 hqj.2
  have hnd:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have Hidx:(fromFrames fs).index.get? fs[f j]!.c0=some (f j):=index_at hnd hh
  have hc:fs[f j]!.c0=shift (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[j]!.c0:=
    (congrArg Frame.c0 Hframe).trans ((queryChart S p).center _)
  have hcut:(sourceFrames lock)[j]!.c0=(cutLocal lock i).c0:=by unfold j nativePoses cutLocal; rfl
  rw [hcut] at hc
  rw [hc] at Hidx
  exact Hidx

theorem center_cut_rep {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) {i:Fin 4} {z:Node}
    (Hz:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hinv:∀ j,stocks j∈inventory) {s:State}
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame p.1 (S.row p.2)) (cutLocal lock i).c0)):
    Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B)
      e eh v vh s ⟨z,stocks⟩ ∧
    s.player=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
      (nativePoses lock)[i.val]!.1:=by
  obtain ⟨q,h,a,ah,Hs,Hq,C,Hfree,Hfree'⟩:=make_at H
  have hslot:=cut_slot_index G hFar hI B hp hr i
  dsimp only at hslot
  have hEq:q=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (nativePoses lock)[i.val]!.1:=
    Option.some.inj (Hq.symm.trans hslot)
  have Hnode:nodeAt G hI B q h=some z:=by
    rw [hEq]
    unfold nativePoses
    exact mapped_cut_label G hFar hI B hp hr Hz h
  refine ⟨⟨Hinv,q,h,a,ah,Hnode,?_,C,Hfree,Hfree'⟩,C.player.trans hEq⟩
  rw [Hs]
  unfold board
  rw [packed_layout_size G hFar hI B]

theorem rep_center_cut {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) {i:Fin 4}
    {e eh v vh:Nat} {c:Config Stock} {s:State}
    (H:Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hq:s.player=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (nativePoses lock)[i.val]!.1):
    AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh c.inventory s
      (shift (macroFrame p.1 (S.row p.2)) (cutLocal lock i).c0):=by
  obtain ⟨_,q,h,a,ah,Hnode,Hs,C,Hfree,Hfree'⟩:=H
  have hp':q=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (nativePoses lock)[i.val]!.1:=C.player.symm.trans Hq
  have hslot:=cut_slot_index G hFar hI B hp hr i
  dsimp only at hslot
  rw [←hp'] at hslot
  refine ⟨q,h,a,ah,?_,hslot,C,Hfree,Hfree'⟩
  rw [Hs]
  unfold board
  rw [packed_layout_size G hFar hI B]

end HyperbolicBugma.PackedCutReadyBridge
