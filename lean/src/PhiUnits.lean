import AddressCoefficients

namespace HyperbolicBugma.PhiUnits
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients

theorem trace_small_square (x : Phi) (hx : tr (sq x)≤2) : x.b=0 := by
  by_cases hb : x.b=0
  · exact hb
  · exfalso
    have H : (1:Int)≤x.b*x.b := by
      have h := natAbs_le_sq x.b
      omega
    rw [trace_square] at hx
    have ha := intSq_nonneg x.a
    have hc := intSq_nonneg (x.a+x.b)
    by_cases he : x.a=0
    · rw [he,Int.zero_add] at hx
      omega
    · have H' : (1:Int)≤x.a*x.a := by
        have h := natAbs_le_sq x.a
        omega
      omega

/-- A unit integral vector in the two-dimensional tangent lattice must be
one of the four signed coordinate vectors. This is the exact arithmetic
D4 restriction underlying independence from address-resolution paths. -/
theorem unit_pair (x y : Phi) (h : (sq x).add (sq y)=Phi.one) :
    (x=Phi.one ∧ y=Phi.zero) ∨
    (x=⟨-1,0⟩ ∧ y=Phi.zero) ∨
    (x=Phi.zero ∧ y=Phi.one) ∨
    (x=Phi.zero ∧ y=⟨-1,0⟩) := by
  have H := congrArg tr h
  rw [tr_add] at H
  have Hx := trace_sq_nonneg x
  have Hy := trace_sq_nonneg y
  have ho : tr Phi.one=2 := by decide
  rw [ho] at H
  have hx := trace_small_square x (by omega)
  have hy := trace_small_square y (by omega)
  have H' := congrArg Phi.a h
  simp [sq,Phi.mul,Phi.add,Phi.one,hx,hy] at H'
  have ha := natAbs_le_sq x.a
  have hb := natAbs_le_sq y.a
  have hax : (x.a.natAbs:Int)+(y.a.natAbs:Int)≤1 := by omega
  by_cases he : x.a=0
  · have hneq : y.a≠0 := by intro he'; simp [he,he'] at H'
    have hzero : x=Phi.zero := by apply phi_ext <;> simp [Phi.zero,hx,he]
    have Hyy : y.a=1 ∨ y.a = -1 := by omega
    rcases Hyy with h1|h2
    · exact Or.inr (Or.inr (Or.inl ⟨hzero,by apply phi_ext <;> simp [Phi.one,h1,hy]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hzero,by apply phi_ext <;> simp [h2,hy]⟩))
  · have Hx' : x.a=1 ∨ x.a = -1 := by omega
    have hy' : y.a=0 := by omega
    have hzero : y=Phi.zero := by apply phi_ext <;> simp [Phi.zero,hy,hy']
    rcases Hx' with h1|h2
    · exact Or.inl ⟨by apply phi_ext <;> simp [Phi.one,h1,hx],hzero⟩
    · exact Or.inr (Or.inl ⟨by apply phi_ext <;> simp [h2,hx],hzero⟩)

end HyperbolicBugma.PhiUnits
