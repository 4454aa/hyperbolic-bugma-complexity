import PackedStripSize
namespace HyperbolicBugma.PackedTemplateBounds
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.PackedWireList HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedStripSize HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.GramInverse
set_option maxHeartbeats 100000
set_option maxRecDepth 10000

noncomputable def rowTemplates {S : GridScale} (G : GridFamily S) (j : Nat) : List (List Frame) :=
  [nativeLocal .lock,nativeLocal .cross,prefixLocal .lock,prefixLocal .cross,
    armLocal G (0,j) .lock [],armLocal G (0,j) .cross [],
    widen (G.horiz j).cells,widen (verticalCells G (0,j))] ++
    (List.finRange 4).map (fun d=>widen (emptySpoke (G.horiz j) d))

noncomputable def templatePool {S : GridScale} (G : GridFamily S) (w : Nat) : List Frame :=
  ((List.range (rowMax w+1)).flatMap (rowTemplates G)).flatten

theorem template_subset {S : GridScale} (G : GridFamily S) (w : Nat) {j : Nat} (hj : j≤rowMax w)
    {fs : List Frame} (hf : fs∈rowTemplates G j) {F : Frame} (hF : F∈fs) : F∈templatePool G w := by
  exact List.mem_flatten.mpr ⟨fs,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hf⟩,hF⟩

theorem length_member_flatten {A : Type} {ls : List (List A)} {xs : List A} (h : xs∈ls) :
    xs.length≤ls.flatten.length := by
  induction ls with
  | nil=>simp at h
  | cons a ls ih=>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have hh:=ih h; omega

theorem template_length {S : GridScale} (G : GridFamily S) (w : Nat) {j : Nat} (hj:j≤rowMax w)
    {fs : List Frame} (hf : fs∈rowTemplates G j) : fs.length≤(templatePool G w).length :=
  length_member_flatten (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hf⟩)

theorem local_native_template {S : GridScale} (G : GridFamily S) (j : Nat) (r : SiteRole) :
    nativeLocal r=[]∨nativeLocal r∈rowTemplates G j := by
  cases r <;> simp [nativeLocal,rowTemplates]

theorem local_prefix_template {S : GridScale} (G : GridFamily S) (j : Nat) (r : SiteRole) :
    prefixLocal r=[]∨prefixLocal r∈rowTemplates G j := by
  cases r <;> simp [prefixLocal,rowTemplates]

theorem widen_append (a b : List Vec) : widen (a++b)=widen a++widen b := by
  unfold widen; exact List.flatMap_append

theorem widen_flatMap {A : Type} (xs : List A) (f:A→List Vec) :
    widen (xs.flatMap f)=xs.flatMap (fun x=>widen (f x)) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [List.flatMap_cons,widen_append,ih]

theorem local_arm_subset {S : GridScale} (G : GridFamily S) (w : Nat) {p : Point} (hp:p.2≤rowMax w)
    (r : SiteRole) (ds : List (Fin 4)) {F : Frame} (hf:F∈armLocal G p r ds) :
    F∈templatePool G w := by
  cases r
  · exact template_subset G w hp (by simp [rowTemplates,armLocal]) hf
  · exact template_subset G w hp (by simp [rowTemplates,armLocal]) hf
  · change F∈widen (ds.flatMap (emptySpoke (G.horiz p.2))) at hf
    rw [widen_flatMap] at hf
    obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp hf
    exact template_subset G w hp (List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨d,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) d,rfl⟩))) hd

theorem local_arm_length {S : GridScale} (G : GridFamily S) (w : Nat) {p : Point} (hp:p.2≤rowMax w)
    (r : SiteRole) (ds : List (Fin 4)) (hd:ds.length≤4) :
    (armLocal G p r ds).length≤4*(templatePool G w).length := by
  cases r
  · exact Nat.le_trans (template_length G w hp (by simp [rowTemplates,armLocal])) (by omega)
  · exact Nat.le_trans (template_length G w hp (by simp [rowTemplates,armLocal])) (by omega)
  · change (widen (ds.flatMap (emptySpoke (G.horiz p.2)))).length≤_
    rw [widen_flatMap]
    have hh:=flatMap_length_bound ds (fun d=>widen (emptySpoke (G.horiz p.2) d)) (templatePool G w).length
      (fun d _=>template_length G w hp (List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨d,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) d,rfl⟩))))
    exact Nat.le_trans hh (by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hd)

theorem local_native_length {S : GridScale} (G : GridFamily S) (w : Nat) {p : Point} (hp:p.2≤rowMax w)
    (r : SiteRole) : (nativeLocal r).length≤(templatePool G w).length := by
  rcases local_native_template G p.2 r with h|h
  · simp [h]
  · exact template_length G w hp h

theorem local_prefix_length {S : GridScale} (G : GridFamily S) (w : Nat) {p : Point} (hp:p.2≤rowMax w)
    (r : SiteRole) : (prefixLocal r).length≤(templatePool G w).length := by
  rcases local_prefix_template G p.2 r with h|h
  · simp [h]
  · exact template_length G w hp h

theorem local_edge_length {S : GridScale} (G : GridFamily S) (w : Nat) {p q : Point}
    (hp:p.2≤rowMax w) (hq:q.2≤rowMax w) :
    (edgeLocal G p q).length≤(templatePool G w).length := by
  unfold edgeLocal
  split
  · rw [List.length_map]; exact template_length G w hp (by simp [rowTemplates,armLocal])
  · split
    · rw [List.length_map]; exact template_length G w hp (by simp [rowTemplates,armLocal])
    · split
      · rw [List.length_map]; exact template_length G w hq (by simp [rowTemplates,armLocal])
      · rw [List.length_map]; exact template_length G w hq (by simp [rowTemplates,armLocal])

theorem local_edge_repr {S : GridScale} (G : GridFamily S) (w : Nat) {p q : Point}
    (hp:p.2≤rowMax w) (hq:q.2≤rowMax w) {F : Frame} (hf:F∈edgeLocal G p q) :
    ∃ i D, (i=p.1∨i=q.1) ∧ D∈templatePool G w ∧ F=compose (eastFrame i) D := by
  unfold edgeLocal at hf
  split at hf
  · obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hf
    exact ⟨p.1,D,Or.inl rfl,template_subset G w hp (by simp [rowTemplates,armLocal]) hD,rfl⟩
  · split at hf
    · obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hf
      exact ⟨p.1,D,Or.inl rfl,template_subset G w hp (by simp [rowTemplates,armLocal]) hD,rfl⟩
    · split at hf
      · obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hf
        exact ⟨q.1,D,Or.inr rfl,template_subset G w hq (by simp [rowTemplates,armLocal]) hD,rfl⟩
      · obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hf
        exact ⟨q.1,D,Or.inr rfl,template_subset G w hq (by simp [rowTemplates,armLocal]) hD,rfl⟩

end HyperbolicBugma.PackedTemplateBounds
