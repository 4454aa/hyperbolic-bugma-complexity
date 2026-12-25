import SlabValidation
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical

def tailSlabs : Nat→List Vec
  | 0 => M++Zbase
  | k+1 => M++(tailSlabs k).map (shift frame)

def periodicMap (n : Nat) : List Vec := A++tailSlabs (n-3)

theorem tail_forward (k : Nat) (p : Vec) (h : p∈tailSlabs k) (j : Nat) :
    strictPos (forward seam0.v (iterate frame j p)) := by
  induction k generalizing p j with
  | zero =>
    rcases List.mem_append.mp h with hm|hz
    · obtain ⟨ha,hb,hc,_⟩ := M_ok hm
      exact forward_positive p ha hb hc j
    · obtain ⟨ha,hb,hc,_⟩ := Z_ok hz
      exact forward_positive p ha hb hc j
  | succ k ih =>
    simp only [tailSlabs,List.mem_append,List.mem_map] at h
    rcases h with hm|⟨q,hq,rfl⟩
    · obtain ⟨ha,hb,hc,_⟩ := M_ok hm
      exact forward_positive p ha hb hc j
    · rw [iterate_shift,← iterate]
      exact ih q hq (j+1)

theorem tail_left {k : Nat} {p : Vec} (hp : p∈tailSlabs k) : strictPos (forward seam0.v p) :=
  tail_forward k p hp 0

theorem shifted_tail_right {k : Nat} {p : Vec} (hp : p∈tailSlabs k) :
    strictPos (forward seam1.v (shift frame p)) := by
  rw [← seam1_shift,shift_forward]
  exact tail_left hp

theorem disjoint_append {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ a∈xs,∀ b∈ys,a≠b) : (xs++ys).Nodup :=
  List.pairwise_append.mpr ⟨hx,hy,hd⟩

theorem tail_nodup (k : Nat) : (tailSlabs k).Nodup := by
  have hm := sorted_nodup slab_sorted.2.1
  induction k with
  | zero =>
    apply disjoint_append hm (sorted_nodup slab_sorted.2.2.2)
    intro a ha b hb he
    subst b
    exact pos_not_nonpos (Z_ok hb).2.2.2 (M_ok ha).2.2.2
  | succ k ih =>
    apply disjoint_append hm (ih.map _ (fun a b h => fun he => h (shift_injective he)))
    intro a ha b hb he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    subst a
    exact pos_not_nonpos (shifted_tail_right hp) (M_ok ha).2.2.2

/-- The infinite family uses distinct exact lattice addresses. In particular
the coefficientwise sign certificates separate any two repeated slabs,
not just the three seams of the finite template. -/
theorem map_nodup (n : Nat) : (periodicMap n).Nodup := by
  apply disjoint_append (sorted_nodup slab_sorted.1) (tail_nodup (n-3))
  intro a ha b hb he
  subst b
  exact pos_not_nonpos (tail_left hb) (A_ok ha)

theorem tail_length (k : Nat) : (tailSlabs k).length=(k+1)*18171+18030 := by
  induction k with
  | zero => simp [tailSlabs,slab_counts.2.1,slab_counts.2.2.2]
  | succ k ih =>
    simp only [tailSlabs,List.length_append,List.length_map,slab_counts.2.1,ih]
    omega

theorem map_length {n : Nat} (h : 3≤n) : (periodicMap n).length=18171*n-12160 := by
  simp only [periodicMap,List.length_append,slab_counts.1,tail_length]
  omega

theorem actual_periodic_cell_count {n : Nat} (hn : 3≤n) :
    (periodicMap n).Nodup ∧ (periodicMap n).length=18171*n-12160 :=
  ⟨map_nodup n,map_length hn⟩

end HyperbolicBugma.Periodic
