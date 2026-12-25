import FermiShoulder

namespace HyperbolicBugma.FermiPositiveScaling
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiShoulder

def absConj (p : Phi) : Phi := if (conj p).positive then conj p else pneg (conj p)

theorem absConj_positive {p : Phi} (hp : p.positive=true) :
    (absConj p).positive=true := by
  have hne : conj p≠Phi.zero := by
    intro h
    have hc:=congrArg conj h
    rw [conj_involutive,show conj Phi.zero=Phi.zero by decide] at hc
    rw [hc] at hp
    contradiction
  unfold absConj
  rcases positive_trichotomy (conj p) with h|h|h
  · exact False.elim (hne h)
  · simp [h]
  · have hfalse := neg_positive_false h
    have he : pneg (pneg (conj p))=conj p := by apply phi_ext <;> simp [pneg,Phi.sub,Phi.zero]
    rw [he] at hfalse
    simp [hfalse,h]

theorem norm_integer (p : Phi) :
    p.mul (conj p)=Z (p.a*p.a+p.a*p.b-p.b*p.b) := by
  unfold conj Z
  apply phi_ext <;> simp [Phi.mul,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega

theorem positive_integer_iff (n : Int) : (Z n).positive=true ↔ 0<n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hn0 : n≤0 := by omega
    by_cases h0 : n=0
    · subst n; contradiction
    · have hneg:=integer_pos (-n) (by omega)
      rw [←z_neg] at hneg
      have hfalse:=neg_positive_false h
      simp_all
  · exact integer_pos n

theorem absConj_product_one {p : Phi} (hp : p.positive=true) :
    Le Phi.one (p.mul (absConj p)) := by
  have hprod := positive_mul hp (absConj_positive hp)
  by_cases hc : (conj p).positive=true
  · simp only [absConj,if_pos hc] at hprod ⊢
    rw [norm_integer] at hprod ⊢
    have h:= (positive_integer_iff _).mp hprod
    change Le (Z 1) _
    exact le_z (by omega)
  · simp only [absConj,if_neg hc] at hprod ⊢
    have he : p.mul (pneg (conj p))=pneg (p.mul (conj p)) := by
      unfold pneg
      rw [pmul_sub,FermiStrip.pmul_zero]
    rw [he,norm_integer,z_neg] at hprod ⊢
    have h:=(positive_integer_iff _).mp hprod
    change Le (Z 1) _
    exact le_z (by omega)

def upper (p : Phi) : Int := 4*(pn p:Int)+1

theorem upper_pos (p : Phi) : 0<upper p := by unfold upper; omega

theorem upper_spec (p : Phi) : Le p (Z (upper p)) :=
  nn_sub_from_not_greater (time_cutoff p)

/-- Explicit positive integer scaling in the native ordered ring. -/
theorem positive_scale {p q : Phi} (hq : q.positive=true) :
    ∃ b : Int,0<b ∧ Le p ((Z (b*b)).mul q) := by
  let N:=upper p
  let M:=upper (absConj q)
  have hN : 0<N:=upper_pos p
  have hM : 0<M:=upper_pos (absConj q)
  have h1:=le_trans (absConj_product_one hq) (le_mul_left (upper_spec (absConj q)) (Or.inr hq))
  have h2:=le_mul_left h1 (integer_nn N (by omega))
  rw [pmul_one] at h2
  have hEq : (Z N).mul (q.mul (Z M))=(Z (N*M)).mul q := by
    rw [←z_mul]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [hEq] at h2
  have h3:=le_trans (upper_spec p) h2
  let b:=N*M+1
  have hNM : 0<N*M := Int.mul_pos hN hM
  have hb : 0<b := by unfold b; omega
  have hb1 : 1≤b := by unfold b; omega
  have hb2 := Int.mul_le_mul_of_nonneg_right hb1 (by omega : 0≤b)
  rw [Int.one_mul] at hb2
  have h4 : N*M≤b*b := by have he : b=N*M+1 := rfl; omega
  exact ⟨b,hb,le_trans h3 (le_mul_right (le_z h4) (Or.inr hq))⟩

/-- An explicit finite angular subdivision always exists, rather than
    assuming a continuous parameter mesh. -/
theorem shoulder_mesh_exists (p : Vec) (hp : Future p) :
    ∃ b : Int,0<b ∧ Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y))))
      ((Z (b*b)).mul (dot p p)) := positive_scale hp.2

end HyperbolicBugma.FermiPositiveScaling
