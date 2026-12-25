import PeriodicMembership
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical

/-- Membership of a query anywhere in the first two-slab window is independent
of the number of subsequent complete interior slabs. -/
theorem first_window {n n' : Nat} {x : Vec}
    (h : nonpos (forward seam0.v x) ∨ middleZone x) :
    x∈periodicMap n ↔ x∈periodicMap n' := by
  rcases h with h|h
  · rw [first_zone h,first_zone h]
  · have hj : (0:Nat)≤n-3 := Nat.zero_le _
    have hj' : (0:Nat)≤n'-3 := Nat.zero_le _
    simpa [iterate] using (middle_zone h hj).trans (middle_zone h hj').symm

/-- A two-middle-slab window can be moved by any number of full periods.
All points tested by a local move, including missing cells, are covered
when they have one of these exact algebraic zone witnesses. -/
theorem middle_window {n n' j j' : Nat} {x : Vec}
    (hj : j+1≤n-3) (hj' : j'+1≤n'-3)
    (h : middleZone x ∨ ∃ y, middleZone y ∧ x=shift frame y) :
    iterate frame j x∈periodicMap n ↔ iterate frame j' x∈periodicMap n' := by
  rcases h with h|⟨y,hy,rfl⟩
  · exact (middle_zone h (by omega)).trans (middle_zone h (by omega)).symm
  · have hcomm (i : Nat) : iterate frame i (shift frame y)=iterate frame (i+1) y := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [iterate,ih]
    rw [hcomm,hcomm]
    exact (middle_zone hy hj).trans (middle_zone hy hj').symm

/-- The terminal two-slab window follows the final block as the chain grows. -/
theorem last_window {n n' : Nat} {x : Vec}
    (h : middleZone x ∨ lastZone x) :
    iterate frame (n-3) x∈periodicMap n ↔ iterate frame (n'-3) x∈periodicMap n' := by
  rcases h with h|h
  · exact (middle_zone h (Nat.le_refl _)).trans (middle_zone h (Nat.le_refl _)).symm
  · exact (last_zone h).trans (last_zone h).symm

end HyperbolicBugma.Periodic
