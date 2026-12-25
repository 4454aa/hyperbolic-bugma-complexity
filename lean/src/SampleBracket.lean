import FieldSampleApprox

namespace HyperbolicBugma.SampleBracket
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.FieldMin HyperbolicBugma.FieldSampleApprox

/-- The integer lower bracket for the reciprocal square-root of phi.
    The two comparisons are exact in the original quadratic field. -/
def QBracket (n q : Int) : Prop :=
  0≤q ∧ NN (defect n q) ∧ (pneg (defect n (q+1))).positive=true

theorem notNN_neg_positive {p : Phi} (h : ¬NN p) : (pneg p).positive=true := by
  rcases positive_trichotomy p with he|he|he
  · exact False.elim (h (Or.inl he))
  · exact False.elim (h (Or.inr he))
  · exact he

theorem bracket_first (n : Int) : ∀ m : Nat,
    NN (defect n m) ∨ ∃ q : Nat,q<m ∧ NN (defect n q) ∧ ¬NN (defect n (q+1)) := by
  intro m
  induction m with
  | zero =>
    left
    change NN (defect n 0)
    have he : defect n 0=⟨n*n,0⟩ := by simp [defect]
    rw [he]; exact integer_nn _ (intSq_nonneg n)
  | succ m ih =>
    by_cases he : NN (defect n (m+1))
    · left
      simpa using he
    · right
      rcases ih with ih|⟨q,hq,h1,h2⟩
      · exact ⟨m,by omega,ih,he⟩
      · exact ⟨q,by omega,h1,h2⟩

theorem bracket_above (n : Int) (hn : 0≤n) : ¬NN (defect n (n+1)) := by
  intro h
  have h' := nn_not_negative h
  have hφ : (⟨-1,1⟩ : Phi).positive=true := by decide
  have hq : (⟨(n+1)*(n+1),0⟩ : Phi).positive=true := integer_pos _ (Int.mul_pos (by omega) (by omega))
  have hmul := positive_mul hφ hq
  have hgap : (⟨2*n+1,0⟩ : Phi).positive=true := integer_pos _ (by omega)
  have hs := positive_add hmul hgap
  have he : ((⟨-1,1⟩ : Phi).mul ⟨(n+1)*(n+1),0⟩).add ⟨2*n+1,0⟩ =pneg (defect n (n+1)) := by
    apply phi_ext <;> simp [defect,pneg,Phi.add,Phi.mul,Phi.sub,Phi.zero,Int.add_mul,Int.mul_add] <;> omega
  rw [he] at hs
  rw [hs] at h'
  contradiction

theorem qbracket_exists (n : Nat) : ∃ q : Nat,q≤n ∧ QBracket n q := by
  rcases bracket_first n (n+1) with h|⟨q,hq,h1,h2⟩
  · exact False.elim (bracket_above n (by omega) (by simpa using h))
  · exact ⟨q,by omega,by omega,h1,notNN_neg_positive h2⟩

theorem defect_lt_linear {n q : Int} (h : QBracket n q) (hqn : q≤n) :
    ((⟨4*n+2,0⟩ : Phi).sub (defect n q)).positive=true := by
  obtain ⟨hq,hdef,hnext⟩ := h
  have hφ : (⟨2,-1⟩ : Phi).positive=true := by decide
  have h2q := integer_pos (2*q+1) (by omega)
  have hprod := positive_mul hφ h2q
  have hdiff := integer_nn (4*(n-q)) (by omega)
  have hplus := positive_add_weak hprod hdiff
  have hsum := positive_add hnext hplus
  have he :
    (pneg (defect n (q+1))).add (((⟨2,-1⟩ : Phi).mul ⟨2*q+1,0⟩).add ⟨4*(n-q),0⟩)=
      (⟨4*n+2,0⟩ : Phi).sub (defect n q) := by
    apply phi_ext <;> simp [defect,pneg,Phi.zero,Phi.add,Phi.sub,Phi.mul,Int.add_mul,Int.mul_add] <;> omega
  rwa [he] at hsum

theorem small_defect (n : Nat) : ∃ q : Nat,q≤n ∧ NN (defect n q) ∧
    ((⟨4*(n:Int)+2,0⟩ : Phi).sub (defect n q)).positive=true := by
  obtain ⟨q,hq,hb⟩ := qbracket_exists n
  exact ⟨q,hq,hb.2.1,defect_lt_linear hb (by omega)⟩

end HyperbolicBugma.SampleBracket
