import PackedCutLookup
import PackedNoncutNoTags
namespace HyperbolicBugma.PackedCutExact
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
open HyperbolicBugma.ModuleCutMap
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames packedAtlas lockR19 crossR19

def nativePoses (lock:Bool):List (Nat×Nat):=if lock then cutPoses else normalCutPoses
theorem poses_len:∀ lock:Bool,(nativePoses lock).length=4:=by native_decide

theorem packed_cut_exact {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    (Hlabel:∀ i:Fin 4,∃ z,sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z)
    (s:State) (q:Nat) (hq:activeR19 lock q=true)
    (Hs:s.player=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) q):
    cut (nodeAt G hI B) s=chartCut (nativePoses lock)
      (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) s:=by
  let fs:=sourceFrames lock
  let ts:=packedAtlas G hI B
  let f:=ProtectedEmbed.slot (queryChart S p) fs ts
  have E:=packed_protected_embed G hFar hI B hp hr
  have hqb:=active_in hq
  have hquery:=active_query hq
  obtain ⟨Hbound,Hframe⟩:=E.frame hqb hquery
  have Hs':s.player=f q:=Hs
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro Hcut
    have Hsome:(nodeAt G hI B (f q) s.cells[s.player]!.h).isSome=true:=by
      unfold cut at Hcut
      exact Hs' ▸ Hcut
    obtain ⟨z,Hz⟩:=Option.isSome_iff_exists.mp Hsome
    obtain ⟨_,Htag⟩:=nodeAt_record G hI B Hz
    change (ts[f q]!.c0,z)∈labelRecords G hI B at Htag
    rw [Hframe,(queryChart S p).center] at Htag
    have hx:∃ i:Fin 4,fs[q]!.c0=(cutLocal lock i).c0:=by
      classical
      by_cases he:∃ i:Fin 4,fs[q]!.c0=(cutLocal lock i).c0
      · exact he
      · have hn:∀ i:Fin 4,fs[q]!.c0≠(cutLocal lock i).c0:=fun i hi=>he ⟨i,hi⟩
        exact False.elim (noncut_native_no_tags G hFar hI B hr hq hn z Htag)
    obtain ⟨i,hi⟩:=hx
    have hiB:i.val<(nativePoses lock).length:=by rw [poses_len];exact i.isLt
    have hidx:((nativePoses lock)[i.val]!).1<fs.size:=(local_cut_index (lock:=lock) (i:=i)).1
    have heq:q=((nativePoses lock)[i.val]!).1:=array_center_inj E.sourceNodup hqb hidx hi
    unfold chartCut
    apply locCut_iff.mpr
    refine ⟨(nativePoses lock)[i.val]!.2,List.mem_map.mpr ⟨(nativePoses lock)[i.val]!,?_,?_⟩⟩
    · rw [getElem!_pos (nativePoses lock) i.val hiB];exact List.getElem_mem _
    · change (f ((nativePoses lock)[i.val]!).1,(nativePoses lock)[i.val]!.2)=(s.player,(nativePoses lock)[i.val]!.2)
      rw [Hs',heq]
  · intro Hcut
    unfold chartCut at Hcut
    obtain ⟨h,hm⟩:=locCut_iff.mp Hcut
    obtain ⟨a,ha,he⟩:=List.mem_map.mp hm
    obtain ⟨i,hi,hi'⟩:=List.mem_iff_getElem.mp ha
    have hi4:i<4:=by simpa [poses_len] using hi
    let I4:Fin 4:=⟨i,hi4⟩
    have heq:f ((nativePoses lock)[I4.val]!).1=s.player:=by
      have H:=congrArg Prod.fst he
      have ha':(nativePoses lock)[I4.val]! = a:=by rw [getElem!_pos (nativePoses lock) i hi]; exact hi'
      rw [ha']
      exact H
    obtain ⟨z,hz⟩:=Hlabel I4
    have Hnode:=mapped_cut_label G hFar hI B hp hr hz s.cells[s.player]!.h
    change nodeAt G hI B (f ((nativePoses lock)[I4.val]!).1) s.cells[s.player]!.h=some z at Hnode
    rw [heq] at Hnode
    exact Option.isSome_iff_exists.mpr ⟨z,Hnode⟩

#print axioms packed_cut_exact
end HyperbolicBugma.PackedCutExact
