import PackedTagGeometry
import PackedAllTagStockGap
namespace HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.SampleMargins
set_option maxHeartbeats 100000
set_option maxRecDepth 10000

def cutIndex (lock : Bool) (i : Fin 4) : Fin 4 := if lock then i else portOrder false i

theorem native_cut_prefix_match : ∀ lock : Bool,∀ i : Fin 4,
    (cutLocal lock i).c0=(prefixFrame lock (cutIndex lock i) 16).c0 := by native_decide

theorem native_cut_early : ∀ lock : Bool,∀ i : Fin 4,
    (PackedNativeCover.nativePrefixCenters lock (cutIndex lock i)).take 18 |>.contains (cutLocal lock i).c0 := by native_decide

theorem native_cut_early_query : ∀ lock : Bool,∀ i : Fin 4,
    (PackedNativeCover.nativePrefixCenters lock (cutIndex lock i)).take 19 |>.contains (cutLocal lock i).c0 := by native_decide

theorem cut_cut_check : ∀ lock : Bool,∀ i k : Fin 4,i≠k→
    ((cutLocal lock i).c0 != (cutLocal lock k).c0) && !computedAdj (cutLocal lock i).c0 (cutLocal lock k).c0 := by native_decide

theorem local_cut_cut_gap {lock : Bool} {i k : Fin 4} (hd:i≠k) :
    (cutLocal lock i).c0≠(cutLocal lock k).c0 ∧ ¬originalEdge (cutLocal lock i).c0 (cutLocal lock k).c0 := by
  have h:=cut_cut_check lock i k hd
  simp only [Bool.and_eq_true,Bool.not_eq_true,bne_iff_ne] at h
  exact ⟨h.1,fun he=>by rw [computedAdj_spec.mpr he] at h; simp at h⟩

theorem local_prefix_cut_gap {lock : Bool} {i k : Fin 4} {F : Frame}
    (hf:F∈outerFrames lock i) :
    F.c0≠(cutLocal lock k).c0∧¬originalEdge F.c0 (cutLocal lock k).c0 := by
  have he:=List.contains_iff_mem.mp (native_cut_early lock k)
  by_cases hd:i=cutIndex lock k
  · subst i
    exact prefix_early_no_contact hf he
  · exact different_prefix_no_contact hd hf (List.mem_of_mem_take he)

inductive DeviceSource (lock : Bool) (j : Nat) (G : GridFamily S) : Fin 4→Frame→Prop where
  | cut (i : Fin 4) : DeviceSource lock j G (cutIndex lock i) (cutLocal lock i)
  | tail (i : Fin 4) (F : Frame) : F∈outerFrames lock i→DeviceSource lock j G i F
  | arm (i : Fin 4) (F : Frame) : F∈widen ((G.device j lock).arms i)→DeviceSource lock j G i F

theorem different_device_source {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (lock : Bool) (j : Nat) {i k : Fin 4} (hd:i≠k) {F H : Frame}
    (hf:DeviceSource lock j G i F) (hh:DeviceSource lock j G k H) :
    F.c0≠H.c0 ∧ ¬originalEdge F.c0 H.c0 := by
  cases hf with
  | cut a=>
    cases hh with
    | cut b=>exact local_cut_cut_gap (fun he=>hd (congrArg (cutIndex lock) he))
    | tail b H hH=>
      have h:=local_prefix_cut_gap (k:=a) hH
      exact ⟨Ne.symm h.1,fun he=>h.2 (originalEdge_symm he)⟩
    | arm b H hH=>
      have hq:=prefix_early_query (List.contains_iff_mem.mp (native_cut_early_query lock a))
      have h:=own_arm_query_no_contact G hFar j lock _ hH hq
      exact ⟨Ne.symm h.1,fun he=>h.2 (originalEdge_symm he)⟩
  | tail a F hF =>
    cases hh with
    | cut b=>exact local_prefix_cut_gap hF
    | tail b H hH=>
      have hm:H∈allPrefixFrames lock _:=List.mem_of_mem_drop hH
      exact different_prefix_no_contact hd hF (List.mem_map.mpr ⟨H,hm,rfl⟩)
    | arm b H hH=>
      have hm:F∈allPrefixFrames lock _:=List.mem_of_mem_drop hF
      have h:=arm_foreign_prefix_no_contact G j lock hd hH (List.mem_map.mpr ⟨F,hm,rfl⟩)
      exact ⟨Ne.symm h.1,fun he=>h.2 (originalEdge_symm he)⟩
  | arm a F hF =>
    cases hh with
    | cut b=>
      exact own_arm_query_no_contact G hFar j lock _ hF
        (prefix_early_query (List.contains_iff_mem.mp (native_cut_early_query lock b)))
    | tail b H hH=>
      have hm:H∈allPrefixFrames lock _:=List.mem_of_mem_drop hH
      exact arm_foreign_prefix_no_contact G j lock (Ne.symm hd) hF (List.mem_map.mpr ⟨H,hm,rfl⟩)
    | arm b H hH=>exact different_arm_halos G j lock hd hF hH

theorem device_tags_source {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) (p : Point) (lock : Bool) {v : Vec} {z : Node}
    (hv:(v,z)∈cutTags (S:=S) hI B p lock++prefixTags (S:=S) hI B p lock++armTags G hI B p lock) :
    ∃ i F,DeviceSource lock p.2 G i F ∧
      v=shift (macroFrame p.1 (S.row p.2)) F.c0 ∧ sideLabel hI B p (cutSector lock i)=some z := by
  simp only [List.mem_append] at hv
  rcases hv with (h|h)|h
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    obtain ⟨hl,F,hF,he⟩:=tagFrames_mem hi
    simp only [List.mem_singleton] at hF
    subst F
    exact ⟨cutIndex lock i,cutLocal lock i,DeviceSource.cut _,he.symm,hl⟩
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    obtain ⟨hl,F,hF,he⟩:=tagFrames_mem hi
    exact ⟨i,F,DeviceSource.tail _ _ hF,he.symm,hl⟩
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    obtain ⟨hl,F,hF,he⟩:=tagFrames_mem hi
    exact ⟨i,F,DeviceSource.arm _ _ hF,he.symm,hl⟩

theorem device_site_same_tag {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) {u v : Vec} {a b : Node}
    (hu:(u,a)∈cutTags (S:=S) hI B p lock++prefixTags (S:=S) hI B p lock++armTags G hI B p lock)
    (hv:(v,b)∈cutTags (S:=S) hI B p lock++prefixTags (S:=S) hI B p lock++armTags G hI B p lock)
    (hc:Contact u v) : a=b := by
  obtain ⟨i,F,hF,rfl,hA⟩:=device_tags_source G hI B p lock hu
  obtain ⟨k,H,hH,rfl,hB⟩:=device_tags_source G hI B p lock hv
  by_cases he:i=k
  · subst k
    exact Option.some.inj (hA.symm.trans hB)
  · exact False.elim (no_contact_neg (transport_no_contact (macro_valid _ _)
        (different_device_source G hFar lock p.2 he hF hH)) hc)

end HyperbolicBugma.PackedDeviceTagSide
