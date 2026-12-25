import AddressCoefficients

namespace HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.Physical HyperbolicBugma.Periodic

theorem square_mod5 {a : Int} (h : (a*a)%5=0) : a%5=0 := by
  rw [Int.mul_emod] at h
  have h0 := Int.emod_nonneg a (by decide : (5:Int)≠0)
  have h5 := Int.emod_lt_of_pos a (by decide : (0:Int)<5)
  have hc : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  rcases hc with hc|hc|hc|hc|hc <;> simp_all

theorem divisible5_of_sq {a b : Int} (he : a*a=5*b*b) : ∃ c : Int,a=5*c := by
  have hm : (a*a)%5=0 := by
    rw [he,Int.mul_assoc,Int.mul_emod]
    simp
  have hd := Int.dvd_of_emod_eq_zero (square_mod5 hm)
  refine ⟨a/5,?_⟩
  rw [Int.mul_comm]
  exact (Int.ediv_mul_cancel hd).symm

/-- Integer irrationality proof used solely to make the sign algorithm
    trichotomy exact: no nonzero rational square root of 5 exists. -/
theorem square5_zero (a b : Int) (he : a*a=5*b*b) : a=0 ∧ b=0 := by
  have aux (m : Nat) : ∀ a b : Int,b.natAbs=m→a*a=5*b*b→a=0∧b=0 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hb he
      by_cases hz : b=0
      · subst b
        simp at he
        exact ⟨(Int.mul_eq_zero.mp he).elim id id, rfl⟩
      · obtain ⟨c,hac⟩:=divisible5_of_sq he
        have hcc : (5*c)*(5*c)=25*(c*c) := by rw [show (25:Int)=5*5 by decide]; ac_rfl
        rw [hac,hcc,show 5*b*b=5*(b*b) by ac_rfl] at he
        have hbc : b*b=5*c*c := by
          rw [show 5*c*c=5*(c*c) by ac_rfl]; omega
        obtain ⟨e,hbe⟩:=divisible5_of_sq hbc
        have hee : (5*e)*(5*e)=25*(e*e) := by rw [show (25:Int)=5*5 by decide]; ac_rfl
        rw [hbe,hee,show 5*c*c=5*(c*c) by ac_rfl] at hbc
        have hce : c*c=5*e*e := by
          rw [show 5*e*e=5*(e*e) by ac_rfl]; omega
        have heabs := congrArg Int.natAbs hbe
        rw [Int.natAbs_mul,show (5:Int).natAbs=5 by decide,hb] at heabs
        have hm : m≠0 := by
          intro hh
          rw [hh] at hb
          have hbb : b=0 := by omega
          contradiction
        have helt : e.natAbs<m := by omega
        obtain ⟨hc,he'⟩:=ih e.natAbs helt c e rfl hce
        simp [hac,hbe,hc,he']
  exact aux b.natAbs a b rfl he

theorem neg_positive_false {p : Phi} (hp : p.positive=true) :
    (pneg p).positive=false := by
  let A := 2*p.a+p.b
  let B := p.b
  change (if 0≤A then if 0≤B then decide (0<A∨0<B)
    else decide (5*B*B<A*A) else if 0<B then decide (A*A<5*B*B) else false)=true at hp
  have hA : 2*(pneg p).a+(pneg p).b= -A := by
    unfold pneg A; simp [Phi.zero,Phi.sub]; omega
  have hB : (pneg p).b= -B := by unfold pneg B; simp [Phi.zero,Phi.sub]
  unfold Phi.positive
  rw [hA,hB]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
  by_cases ha : 0<A
  · by_cases hb : 0≤B
    · simp [show 0≤A by omega,ha,hb,show ¬0≤-A by omega,show ¬0< -B by omega]
    · simp [show 0≤A by omega,hb] at hp
      simp [show ¬0≤-A by omega,show 0< -B by omega,show ¬A*A<5*B*B by omega]
  · by_cases haz : A=0
    · have hb : 0<B := by
        by_cases hb : 0≤B
        · simp [haz,hb] at hp; omega
        · simp [haz,hb] at hp
          have H := HyperbolicBugma.AddressCoefficients.intSq_nonneg B
          have he : 5*B*B=5*(B*B) := by ac_rfl
          rw [he] at hp
          omega
      simp [haz,show 0≤B by omega,show ¬0≤-B by omega,
        show ¬5*B*B<0 by rw [show 5*B*B=5*(B*B) by ac_rfl]; have H:=HyperbolicBugma.AddressCoefficients.intSq_nonneg B; omega]
    · have hb : 0<B := by
        by_cases hb : 0<B
        · exact hb
        · simp [show ¬0≤A by omega,hb] at hp
      simp [show ¬0≤A by omega,hb] at hp
      simp [show 0≤-A by omega,show ¬0≤-B by omega,show ¬5*B*B<A*A by omega]

theorem positive_trichotomy (p : Phi) :
    p=Phi.zero ∨ p.positive=true ∨ (pneg p).positive=true := by
  by_cases hp : p.positive=true
  · exact Or.inr (Or.inl hp)
  · by_cases hn : (pneg p).positive=true
    · exact Or.inr (Or.inr hn)
    · left
      have hp' : p.positive=false := by cases h:p.positive <;> simp_all
      have hn' : (pneg p).positive=false := by cases h:(pneg p).positive <;> simp_all
      let A:=2*p.a+p.b
      let B:=p.b
      change (if 0≤A then if 0≤B then decide (0<A∨0<B)
        else decide (5*B*B<A*A) else if 0<B then decide (A*A<5*B*B) else false)=false at hp'
      have hA : 2*(pneg p).a+(pneg p).b= -A := by
        unfold pneg A; simp [Phi.zero,Phi.sub]; omega
      have hB : (pneg p).b= -B := by unfold pneg B; simp [Phi.zero,Phi.sub]
      unfold Phi.positive at hn'
      rw [hA,hB] at hn'
      simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg] at hn'
      have hz : A=0∧B=0 := by
        by_cases ha : 0<A
        · by_cases hb : 0≤B
          · simp [show 0≤A by omega,ha,hb] at hp'
          · simp [show 0≤A by omega,hb] at hp'
            simp [show ¬0≤-A by omega,show 0< -B by omega] at hn'
            exact square5_zero A B (by omega)
        · by_cases haz : A=0
          · by_cases hb : 0≤B
            · simp [haz,hb] at hp'; omega
            · simp [haz,show 0≤-B by omega] at hn'; omega
          · by_cases hb : 0<B
            · simp [show ¬0≤A by omega,hb] at hp'
              simp [show 0≤-A by omega,show ¬0≤-B by omega] at hn'
              exact square5_zero A B (by omega)
            · simp [show 0≤-A by omega,show 0≤-B by omega,show 0< -A by omega] at hn'
      unfold A B at hz
      apply phi_ext <;> simp [Phi.zero] <;> omega

end HyperbolicBugma.QuadraticOrder
