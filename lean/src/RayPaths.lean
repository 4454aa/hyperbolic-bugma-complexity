import RaySteps
namespace HyperbolicBugma.RayPaths
open HyperbolicBugma.Physical HyperbolicBugma.StraightFrames
open HyperbolicBugma.FullGeometry HyperbolicBugma.FullRules HyperbolicBugma.FullState
theorem ray_member (n : Nat) (fs : Vector Frame n) (floor : Fin n→Option (Fin 7))
    (hf : goodFrames fs) (fuel : Nat) (p q : Fin n) (h d : Facing)
    (hm : (q,d)∈rayAux (build fs floor) fuel p h) :
    ∃ k : Nat, 0<k ∧ k≤fuel ∧ fs[q].c0=straightCenter fs[p] h k := by
  induction fuel generalizing p h with
  | zero => simp [rayAux] at hm
  | succ f ih =>
    simp only [rayAux] at hm
    cases hs : (build fs floor).step p h with
    | none => simp [hs] at hm
    | some x =>
      rcases x with ⟨u,hd⟩
      simp only [hs] at hm
      rcases List.mem_cons.mp hm with hm|hm
      · have H : (u,hd)=(q,d) := hm.symm
        cases H
        have hs' : stepOf fs p h=some (q,d) := hs
        have ht := step_straight_advance fs hf p q h d hs' 0
        rw [straight_zero] at ht
        exact ⟨1,by omega,by omega,ht⟩
      · obtain ⟨k,hk,hkf,hqt⟩ := ih u hd hm
        have hs' : stepOf fs p h=some (u,hd) := hs
        have ht := step_straight_advance fs hf p u h hd hs' k
        exact ⟨k+1,by omega,by omega,hqt.trans ht⟩

theorem ray_no_return {n : Nat} (fs : Vector Frame n) (floor : Fin n→Option (Fin 7))
    (hf : goodFrames fs) (fuel : Nat) (p : Fin n) (h : Facing) :
    p∉(rayAux (build fs floor) fuel p h).map Prod.fst := by
  intro hp
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hp
  rcases x with ⟨q,d⟩
  simp only at he
  subst q
  obtain ⟨k,hk,_,hh⟩ := ray_member n fs floor hf fuel p p h d hx
  rw [←straight_zero fs[p] h] at hh
  have H := straight_unique fs[p] (hf p).1 h hh
  omega

theorem ray_nodup {n : Nat} (fs : Vector Frame n) (floor : Fin n→Option (Fin 7))
    (hf : goodFrames fs) (fuel : Nat) (p : Fin n) (h : Facing) :
    ((rayAux (build fs floor) fuel p h).map Prod.fst).Nodup := by
  induction fuel generalizing p h with
  | zero => simp [rayAux]
  | succ f ih =>
    simp only [rayAux]
    cases hs : (build fs floor).step p h with
    | none => simp
    | some x =>
      rcases x with ⟨q,d⟩
      simp only [List.map_cons,List.nodup_cons]
      exact ⟨ray_no_return fs floor hf f q d,ih q d⟩

private theorem nodup_nat_bound (n : Nat) (xs : List Nat) (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have h := hb x (by simp); omega
  | succ n ih =>
    by_cases h : n ∈ xs
    · have hsmall : ∀ x ∈ xs.erase n, x < n := by
        intro x hx
        obtain ⟨hne,hm⟩ := (hn.mem_erase_iff.mp hx)
        have := hb x hm
        omega
      have hl := ih (xs.erase n) (hn.erase n) hsmall
      rw [List.length_erase_of_mem h] at hl
      omega
    · apply Nat.le_trans (ih xs hn ?_) (Nat.le_succ n)
      intro x hx
      have hb' := hb x hx
      have hne : x ≠ n := fun he => h (he ▸ hx)
      omega

theorem nodup_fin_bound {n : Nat} (xs : List (Fin n)) (hn : xs.Nodup) : xs.length≤n := by
  have H : (xs.map Fin.val).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
      apply List.nodup_cons.mpr
      refine ⟨?_,ih h2⟩
      intro hm
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
      exact h1 (Fin.ext he ▸ hq)
  have hb : ∀ x∈xs.map Fin.val, x<n := by
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact q.isLt
  simpa using nodup_nat_bound n (xs.map Fin.val) H hb

theorem ray_strict_bound {n : Nat} (fs : Vector Frame n) (floor : Fin n→Option (Fin 7))
    (hf : goodFrames fs) (fuel : Nat) (p : Fin n) (h : Facing) :
    (rayAux (build fs floor) fuel p h).length<n := by
  have H : (p::((rayAux (build fs floor) fuel p h).map Prod.fst)).Nodup :=
    List.nodup_cons.mpr ⟨ray_no_return fs floor hf fuel p h,ray_nodup fs floor hf fuel p h⟩
  have H' := nodup_fin_bound _ H
  simp at H'
  omega

theorem ray_fuel_stable {n : Nat} (g : Geometry n) (fuel extra : Nat) (p : Fin n) (h : Facing)
    (hs : (rayAux g fuel p h).length<fuel) :
    rayAux g (fuel+extra) p h=rayAux g fuel p h := by
  induction fuel generalizing p h with
  | zero => simp [rayAux] at hs
  | succ f ih =>
    simp only [rayAux] at hs
    rw [show f+1+extra=f+extra+1 by omega]
    simp only [rayAux]
    cases he : g.step p h with
    | none => rfl
    | some x =>
      rcases x with ⟨q,d⟩
      simp only [he,List.length_cons] at hs
      change (q,d)::rayAux g (f+extra) q d = (q,d)::rayAux g f q d
      rw [ih q d (by omega)]

theorem ray_unbounded_agreement {n : Nat} (fs : Vector Frame n) (floor : Fin n→Option (Fin 7))
    (hf : goodFrames fs) (extra : Nat) (p : Fin n) (h : Facing) :
    rayAux (build fs floor) (n+extra) p h=ray (build fs floor) p h :=
  ray_fuel_stable _ n extra p h (ray_strict_bound fs floor hf n p h)

end HyperbolicBugma.RayPaths
