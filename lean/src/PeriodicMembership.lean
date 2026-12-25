import PeriodicMap
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical

def grows (x : Vec) : Prop :=
  strictPos (B x 0) ∧ nonneg (D x 0) ∧ coeffLE (D x 0) (D x 1)

def middleZone (x : Vec) : Prop := grows x ∧ nonpos (forward seam1.v x)
def lastZone (x : Vec) : Prop := grows x ∧ strictPos (forward seam1.v x)
instance (x : Vec) : Decidable (grows x) := by unfold grows; infer_instance
instance (x : Vec) : Decidable (middleZone x) := by unfold middleZone; infer_instance
instance (x : Vec) : Decidable (lastZone x) := by unfold lastZone; infer_instance

theorem zone_growth {x : Vec} (h : grows x) (n : Nat) :
    strictPos (forward seam0.v (iterate frame n x)) := forward_positive x h.1 h.2.1 h.2.2 n

theorem zone_after {x : Vec} (h : grows x) (n : Nat) :
    strictPos (forward seam1.v (iterate frame (n+1) x)) := by
  rw [previous_seam]
  exact zone_growth h n

theorem mem_shift_iff {xs : List Vec} {x : Vec} :
    shift frame x∈xs.map (shift frame) ↔ x∈xs := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := List.mem_map.mp h
    exact (shift_injective hb) ▸ ha
  · intro h
    exact List.mem_map.mpr ⟨x,h,rfl⟩

/-- A query in the first slab cannot be supplied by any later slab. -/
theorem first_zone {n : Nat} {x : Vec} (h : nonpos (forward seam0.v x)) :
    x∈periodicMap n ↔ x∈A := by
  constructor
  · intro hx
    rcases List.mem_append.mp hx with ha|ht
    · exact ha
    · exact False.elim (pos_not_nonpos (tail_left ht) h)
  · intro ha
    exact List.mem_append.mpr (Or.inl ha)

theorem middle_base {k : Nat} {x : Vec} (h : middleZone x) :
    x∈tailSlabs k ↔ x∈M := by
  cases k with
  | zero =>
    change x∈M++Zbase ↔ x∈M
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hm|hz
      · exact hm
      · exact False.elim (pos_not_nonpos (Z_ok hz).2.2.2 h.2)
    · intro hm; exact List.mem_append.mpr (Or.inl hm)
  | succ k =>
    change x∈M++(tailSlabs k).map (shift frame) ↔ x∈M
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hm|hs
      · exact hm
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hs
        exact False.elim (pos_not_nonpos (shifted_tail_right hy) h.2)
    · intro hm; exact List.mem_append.mpr (Or.inl hm)

theorem shifted_middle {x : Vec} (h : middleZone x) (k j : Nat) (hj : j≤k) :
    iterate frame j x∈tailSlabs k ↔ x∈M := by
  induction j generalizing k with
  | zero => exact middle_base (k:=k) h
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [tailSlabs,iterate,List.mem_append,mem_shift_iff]
      have hn : shift frame (iterate frame j x)∉M := by
        intro hm
        exact pos_not_nonpos (zone_after h.1 j) (M_ok hm).2.2.2
      simp [hn,ih k (by omega)]

theorem middle_zone {n j : Nat} {x : Vec} (h : middleZone x) (hj : j≤n-3) :
    iterate frame j x∈periodicMap n ↔ x∈M := by
  unfold periodicMap
  rw [List.mem_append]
  have hn : iterate frame j x∉A := fun ha=>pos_not_nonpos (zone_growth h.1 j) (A_ok ha)
  simp [hn,shifted_middle h (n-3) j hj]

theorem last_base {x : Vec} (h : lastZone x) : x∈tailSlabs 0 ↔ x∈Zbase := by
  change x∈M++Zbase ↔ x∈Zbase
  rw [List.mem_append]
  have hn : x∉M := fun hm=>pos_not_nonpos h.2 (M_ok hm).2.2.2
  simp [hn]

theorem shifted_last {x : Vec} (h : lastZone x) (k : Nat) :
    iterate frame k x∈tailSlabs k ↔ x∈Zbase := by
  induction k with
  | zero => exact last_base h
  | succ k ih =>
    rw [tailSlabs,iterate,List.mem_append,mem_shift_iff]
    have hn : shift frame (iterate frame k x)∉M := fun hm=>pos_not_nonpos (zone_after h.1 k) (M_ok hm).2.2.2
    simp [hn,ih]

theorem last_zone {n : Nat} {x : Vec} (h : lastZone x) :
    iterate frame (n-3) x∈periodicMap n ↔ x∈Zbase := by
  unfold periodicMap
  rw [List.mem_append]
  have hn : iterate frame (n-3) x∉A := fun ha=>pos_not_nonpos (zone_growth h.1 _) (A_ok ha)
  simp [hn,shifted_last h]

end HyperbolicBugma.Periodic
