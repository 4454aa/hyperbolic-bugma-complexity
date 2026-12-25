import PackedOpenClassification
namespace HyperbolicBugma.PackedOpenCover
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
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedLockRegions HyperbolicBugma.IncidentLabels
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.PackedTemplateBounds HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.PackedOpenClassification
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
attribute [local irreducible] lockFrames crossFrames lockR19 crossR19 labelRecords sites allEdges siteTags

theorem tagFrames_intro {f : Frame→Frame} {xs : List Frame} {z : Option Node} {F : Frame} {n : Node}
    (hf:F∈xs) (hz:z=some n) : ((f F).c0,n)∈tagFrames f xs z := by
  rw [hz]; exact List.mem_map.mpr ⟨F,hf,rfl⟩

theorem site_record_mem {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) {r : VecRecord}
    (hr:r∈siteTags G hI B p) : r∈labelRecords G hI B := by
  unfold labelRecords
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p,hp,hr⟩))))

def NativeAt {S : GridScale} {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (v : Vec) : Prop :=
  ∃ p∈sites hI B,∃ lock : Bool,siteRole hI B p=roleOf lock ∧
    ∃ q,activeR19 lock q=true ∧ v=(queryChart S p).pt (sourceFrames lock)[q]!.c0

theorem local_active_native {S : GridScale} {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp:p∈sites hI B) {lock : Bool} (hr:siteRole hI B p=roleOf lock)
    {v : Vec} (hv:v∈activeCenters lock) : NativeAt (S:=S) hI B (shift (macroFrame p.1 (S.row p.2)) v) := by
  obtain ⟨q,hq,rfl⟩:=active_center_spec hv
  exact ⟨p,hp,lock,hr,q,hq,rfl⟩

theorem local_outer_tag {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B)
    {lock : Bool} (hr:siteRole hI B p=roleOf lock) {i : Fin 4} {F : Frame} (hf:F∈outerFrames lock i) :
    ∃ z,(shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈labelRecords G hI B := by
  obtain ⟨z,hz⟩:=device_side_some hI B hr i
  have hh : (shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈prefixTags (S:=S) hI B p lock :=
    List.mem_flatMap.mpr ⟨i,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) i,tagFrames_intro hf hz⟩
  refine ⟨z,site_record_mem G hI B hp ?_⟩
  unfold siteTags
  rw [hr]
  cases lock <;> exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hh)))

theorem local_arm_tag {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B)
    {lock : Bool} (hr:siteRole hI B p=roleOf lock) {F : Frame} (hf:F∈armLocal G p (roleOf lock) (activeSides hI B p)) :
    ∃ z,(shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈labelRecords G hI B := by
  rw [arm_role,widen_flatMap] at hf
  obtain ⟨i,hi,hf⟩:=List.mem_flatMap.mp hf
  obtain ⟨z,hz⟩:=device_side_some hI B hr i
  have hh : (shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈armTags G hI B p lock :=
    List.mem_flatMap.mpr ⟨i,hi,tagFrames_intro hf hz⟩
  refine ⟨z,site_record_mem G hI B hp ?_⟩
  unfold siteTags
  rw [hr]
  cases lock <;> exact List.mem_append.mpr (Or.inr hh)

theorem local_blank_tag {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B)
    (hr:siteRole hI B p=.plain) {F : Frame}
    (hf:F∈armLocal G p .plain (activeSides hI B p)) :
    ∃ z,(shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈labelRecords G hI B := by
  change F∈widen ((activeSides hI B p).flatMap (emptySpoke (G.horiz p.2))) at hf
  rw [widen_flatMap] at hf
  obtain ⟨d,hd,hdf⟩:=List.mem_flatMap.mp hf
  obtain ⟨z,hz⟩:=active_side_some hI B hd
  refine ⟨z,site_record_mem G hI B hp ?_⟩
  unfold siteTags; rw [hr]
  unfold plainTags
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨d,hd,tagFrames_intro hdf hz⟩))

theorem native_chunk_cover {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B)
    {lock : Bool} (hr:siteRole hI B p=roleOf lock) {F : Frame} (hf:F∈nativeFrames lock) :
    (∃ z,(shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈labelRecords G hI B)∨
      NativeAt (S:=S) hI B (shift (macroFrame p.1 (S.row p.2)) F.c0) := by
  rcases native_active_or_outer hf with h|⟨i,H,hH,he⟩
  · exact Or.inr (local_active_native hI B hp hr h)
  · rw [he]
    exact Or.inl (local_outer_tag G hI B hp hr hH)

theorem prefix_chunk_cover {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B)
    {lock : Bool} (hr:siteRole hI B p=roleOf lock) {F : Frame} (hf:F∈prefixLocal (roleOf lock)) :
    (∃ z,(shift (macroFrame p.1 (S.row p.2)) F.c0,z)∈labelRecords G hI B)∨
      NativeAt (S:=S) hI B (shift (macroFrame p.1 (S.row p.2)) F.c0) := by
  rw [prefix_role] at hf
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hf
  rcases prefix_active_or_outer hi with h|h
  · exact Or.inr (local_active_native hI B hp hr h)
  · exact Or.inl (local_outer_tag G hI B hp hr h)

theorem tagged_or_native_active {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {F : Frame} (hf:F∈(packedAtlas G hI B).toList) :
    (∃ z,(F.c0,z)∈labelRecords G hI B)∨NativeAt (S:=S) hI B F.c0 := by
  rcases priority_subset hf with hb|he
  · obtain ⟨p,hp,hF⟩:=List.mem_flatMap.mp hb
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
    cases hr:siteRole hI B p
    · exact native_chunk_cover G hI B hp (lock:=true) hr (by rwa [hr] at hD)
    · exact native_chunk_cover G hI B hp (lock:=false) hr (by rwa [hr] at hD)
    · rw [hr] at hD; simp [nativeLocal] at hD
  · simp only [List.flatten_append,List.mem_append] at he
    rcases he with (he|he)|he
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hfs
      obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
      cases hr:siteRole hI B p
      · exact prefix_chunk_cover G hI B hp (lock:=true) hr (by rwa [hr] at hD)
      · exact prefix_chunk_cover G hI B hp (lock:=false) hr (by rwa [hr] at hD)
      · rw [hr] at hD; simp [prefixLocal] at hD
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hfs
      obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
      cases hr:siteRole hI B p
      · exact Or.inl (local_arm_tag G hI B hp (lock:=true) hr (by rwa [hr] at hD))
      · exact Or.inl (local_arm_tag G hI B hp (lock:=false) hr (by rwa [hr] at hD))
      · exact Or.inl (local_blank_tag G hI B hp hr (by rwa [hr] at hD))
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp hfs
      refine Or.inl ⟨wireLabel e.wire,?_⟩
      unfold labelRecords
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,he,tagFrames_intro hF rfl⟩))

end HyperbolicBugma.PackedOpenCover
