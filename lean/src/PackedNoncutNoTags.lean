import PackedDeviceTagSide
namespace HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedRegionVacancy
set_option maxHeartbeats 100000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames lockR19 crossR19 labelRecords sites allEdges siteTags

def activeR19 (lock : Bool) (q : Nat) : Bool := if lock then lockR19 q else crossR19 q

theorem active_query {lock : Bool} {q : Nat} (hq:activeR19 lock q=true) :
    queryLocal lock (sourceFrames lock)[q]!.c0 := by
  cases lock
  · change crossR19 q=true at hq
    change crossQ19 crossFrames[q]!.c0
    exact (row_guard_sound cross_row_guard19 (crossR19_in hq) hq (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1
  · change lockR19 q=true at hq
    change lockQ19 lockFrames[q]!.c0
    exact (row_guard_sound lock_row_guard19 (lockR19_in hq) hq (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1

theorem active_in {lock : Bool} {q : Nat} (hq:activeR19 lock q=true) : q<(sourceFrames lock).size := by
  cases lock
  · exact crossR19_in hq
  · exact lockR19_in hq

def activeOuterCheck (lock : Bool) (i : Fin 4) : Bool :=
    let ss:=centersSet ((outerFrames lock i).map Frame.c0)
    (List.range (sourceFrames lock).size).all fun q=>
      !(activeR19 lock q) || !ss.contains (sourceFrames lock)[q]!.c0

theorem active_outer_checked : ∀ lock : Bool,∀ i : Fin 4,activeOuterCheck lock i=true := by native_decide

theorem outer_not_active {lock : Bool} {q : Nat} (hq:activeR19 lock q=true)
    {i : Fin 4} {F : Frame} (hF:F∈outerFrames lock i) : F.c0≠(sourceFrames lock)[q]!.c0 := by
  have hh:=active_outer_checked lock i
  unfold activeOuterCheck at hh
  have h:=List.all_eq_true.mp hh q (List.mem_range.mpr (active_in hq))
  simp only [hq,Bool.not_true,Bool.false_or,Bool.not_eq_true] at h
  intro he
  have hm:((centersSet ((outerFrames lock i).map Frame.c0)).contains F.c0)=true:=by
    rw [centersSet_contains,List.contains_iff_mem]
    exact List.mem_map.mpr ⟨F,hF,rfl⟩
  rw [he] at hm
  simp [hm] at h

theorem device_noncut_no_tag {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) {q : Nat} (hq:activeR19 lock q=true)
    (hn:∀ i : Fin 4,(sourceFrames lock)[q]!.c0≠(cutLocal lock i).c0) (z : Node) :
    ((queryChart S p).pt (sourceFrames lock)[q]!.c0,z)∉
      cutTags (S:=S) hI B p lock++prefixTags (S:=S) hI B p lock++armTags G hI B p lock := by
  intro h
  obtain ⟨i,F,hF,he,hl⟩:=device_tags_source G hI B p lock h
  have hEq: (sourceFrames lock)[q]!.c0=F.c0:=(queryChart S p).inj _ _ he
  cases hF with
  | cut i=>exact hn i hEq
  | tail i F hF=>exact outer_not_active hq hF hEq.symm
  | arm i F hF=>
    exact own_arms_query_clear G hFar p.2 lock (active_query hq) (by
      rw [PackedTemplateBounds.widen_flatMap]
      exact List.mem_flatMap.mpr ⟨_,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) _,hF⟩) hEq

theorem noncut_native_no_tags {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} {lock : Bool} (hr:siteRole hI B p=roleOf lock)
    {q : Nat} (hq:activeR19 lock q=true)
    (hn:∀ i : Fin 4,(sourceFrames lock)[q]!.c0≠(cutLocal lock i).c0) (z : Node) :
    ((queryChart S p).pt (sourceFrames lock)[q]!.c0,z)∉labelRecords G hI B := by
  intro h
  have hq':=active_query hq
  have hbox:=query_box (S:=S) (p:=p) hq'
  have hSite : ∀ t, ((queryChart S p).pt (sourceFrames lock)[q]!.c0,z)∈siteTags G hI B t→False:=by
    intro t ht
    by_cases he:t=p
    · subst t
      unfold siteTags at ht
      rw [hr] at ht
      cases lock
      · exact device_noncut_no_tag G hFar hI B p false hq hn z ht
      · exact device_noncut_no_tag G hFar hI B p true hq hn z ht
    · have hh:=distinct_box_no_contact he (site_tag_box G hI B t ht) hbox
      exact hh.1 rfl
  unfold labelRecords at h
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp h
    apply hSite t
    unfold siteTags
    split at ht
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
    · simp at ht
  · obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp h
    exact hSite t ht
  · obtain ⟨e,_,he⟩:=List.mem_flatMap.mp h
    obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem he
    exact edge_query_free G p e.src e.dst hq' hF hEq.symm

end HyperbolicBugma.PackedNoncutNoTags
