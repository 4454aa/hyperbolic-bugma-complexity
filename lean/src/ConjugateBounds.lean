import QuadraticProduct
import QuadraticTrichotomy
import DistanceCoefficient

namespace HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder

def NN (p : Phi) : Prop := p=Phi.zero ∨ p.positive=true

theorem nn_add {p q : Phi} (hp : NN p) (hq : NN q) : NN (p.add q) := by
  rcases hp with rfl|hp
  · simpa [Phi.add,Phi.zero] using hq
  · rcases hq with rfl|hq
    · exact Or.inr (by simpa [Phi.add,Phi.zero] using hp)
    · exact Or.inr (positive_add hp hq)

theorem nn_mul {p q : Phi} (hp : NN p) (hq : NN q) : NN (p.mul q) := by
  rcases hp with rfl|hp
  · exact Or.inl (by simp [Phi.mul,Phi.zero])
  · rcases hq with rfl|hq
    · exact Or.inl (by simp [Phi.mul,Phi.zero])
    · exact Or.inr (positive_mul hp hq)

theorem nn_square (p : Phi) : NN (sq p) := by
  rcases positive_trichotomy p with h|h|h
  · subst p; exact Or.inl (by decide)
  · exact Or.inr (positive_mul h h)
  · have h' := positive_mul h h
    have he : (pneg p).mul (pneg p)=sq p := by
      apply phi_ext <;> simp [pneg,sq,Phi.mul,Phi.zero,Phi.sub,Int.neg_mul,Int.mul_neg]
    rw [he] at h'
    exact Or.inr h'

theorem nn_not_negative {p : Phi} (h : NN p) : (pneg p).positive=false := by
  rcases h with rfl|h
  · decide
  · exact neg_positive_false h

theorem nn_add_zero (p : Phi) : p.add Phi.zero=p := by apply phi_ext <;> simp [Phi.add,Phi.zero]
theorem nn_zero_add (p : Phi) : Phi.zero.add p=p := by apply phi_ext <;> simp [Phi.add,Phi.zero]

/-- Conjugation changes the space-like entries of the Lorentz form
    into positive-definite entries. This supplies a uniform bound on
    the second real embedding even for centers very far from the origin. -/
theorem conjugate_center_norm {v : Vec} (h : dot v v=Phi.one) :
    (sq (conj v.k)).add ((⟨-1,1⟩ : Phi).mul ((sq (conj v.x)).add (sq (conj v.y))))=Phi.one := by
  have hc := congrArg conj h
  unfold dot at hc
  rw [conj_sub,conj_mul,conj_mul,conj_add,conj_mul,conj_mul] at hc
  have hphi : conj phi=⟨1,-1⟩ := by decide
  have h1 : conj Phi.one=Phi.one := by decide
  rw [hphi,h1] at hc
  change (sq (conj v.k)).sub ((⟨1,-1⟩ : Phi).mul ((sq (conj v.x)).add (sq (conj v.y))))=Phi.one at hc
  apply phi_ext
  · have hh := congrArg Phi.a hc
    simp [Phi.add,Phi.sub,Phi.mul] at hh ⊢
    omega
  · have hh := congrArg Phi.b hc
    simp [Phi.add,Phi.sub,Phi.mul] at hh ⊢
    omega

theorem product_difference_square (p : Phi) :
    (p.sub Phi.one).mul (p.add Phi.one)=(sq p).sub Phi.one := by
  apply phi_ext <;> simp [sq,Phi.sub,Phi.add,Phi.one,Phi.mul,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul] <;> omega

theorem upper_from_sq {p : Phi} (h : NN (Phi.one.sub (sq p))) :
    (p.sub Phi.one).positive=false := by
  by_cases hp : (p.sub Phi.one).positive=true
  · have ha := positive_add hp (show (⟨2,0⟩ : Phi).positive=true by decide)
    have he : (p.sub Phi.one).add ⟨2,0⟩=p.add Phi.one := by
      apply phi_ext <;> simp [Phi.sub,Phi.one,Phi.add] <;> omega
    rw [he] at ha
    have hm:=positive_mul hp ha
    rw [product_difference_square] at hm
    have hn := nn_not_negative h
    have hne : pneg (Phi.one.sub (sq p))=(sq p).sub Phi.one := by
      apply phi_ext <;> simp [pneg,Phi.zero,Phi.sub,Phi.one] <;> omega
    rw [hne] at hn
    simp_all
  · cases h:(p.sub Phi.one).positive <;> simp_all

theorem both_from_sq {p : Phi} (h : NN (Phi.one.sub (sq p))) :
    (p.sub Phi.one).positive=false ∧
    ((pneg p).sub Phi.one).positive=false := by
  have he : sq (pneg p)=sq p := by
    apply phi_ext <;> simp [pneg,sq,Phi.zero,Phi.sub,Phi.mul,Int.neg_mul,Int.mul_neg]
  exact ⟨upper_from_sq h,upper_from_sq (he ▸ h)⟩

theorem conjugate_time_bound {v : Vec} (hv : dot v v=Phi.one) :
    ((conj v.k).sub Phi.one).positive=false ∧
    ((pneg (conj v.k)).sub Phi.one).positive=false := by
  have h := conjugate_center_norm hv
  have hp : NN (⟨-1,1⟩ : Phi) := Or.inr (by decide)
  have hh := nn_mul hp (nn_add (nn_square (conj v.x)) (nn_square (conj v.y)))
  have he : Phi.one.sub (sq (conj v.k))=
      (⟨-1,1⟩ : Phi).mul ((sq (conj v.x)).add (sq (conj v.y))) := by
    apply phi_ext
    · have h1 := congrArg Phi.a h
      simp [Phi.add,Phi.sub] at h1 ⊢; omega
    · have h1 := congrArg Phi.b h
      simp [Phi.add,Phi.sub] at h1 ⊢; omega
  exact both_from_sq (he ▸ hh)

/-- Exact magnitude bound for the six signed integers of a real
    lattice center, in terms only of its positive time coordinate. -/
theorem center_time_coeff {v : Vec} {M : Int} (hM : 0≤M) (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) (hK : (v.k.sub ⟨M,0⟩).positive=false) :
    (pn v.k:Int)≤2*(M+2) := by
  obtain ⟨h1,h2⟩:=conjugate_time_bound hv
  exact coeff_bound hM (neg_positive_false hp) hK h1 h2

theorem center_spatial_bound {v : Vec} (hv : dot v v=Phi.one) :
    pn v.x+pn v.y≤16*(pn v.k*pn v.k)+8 := by
  have hs : (sq (phi.mul v.x)).add (sq (phi.mul v.y))=phi.mul ((sq v.k).sub Phi.one) := by
    rw [sq_mul,sq_mul,←pmul_add]
    unfold sq
    rw [pmul_assoc]
    change phi.mul (phi.mul ((sq v.x).add (sq v.y)))=phi.mul ((sq v.k).sub Phi.one)
    rw [gram_center v hv]
  have h := congrArg tr hs
  rw [tr_add] at h
  have hx := pn_le_trace_square (phi.mul v.x)
  have hy := pn_le_trace_square (phi.mul v.y)
  have hT := trace_le_norm (phi.mul ((sq v.k).sub Phi.one))
  have hM := pn_mul phi ((sq v.k).sub Phi.one)
  have hS := pn_sub (sq v.k) Phi.one
  have hK := pn_mul v.k v.k
  change pn (sq v.k)≤2*pn v.k*pn v.k at hK
  rw [Nat.mul_assoc] at hK
  have hp : pn phi=1 := by decide
  have h1 : pn Phi.one=1 := by decide
  rw [hp] at hM
  rw [h1] at hS
  have hpx := pn_unscale_phi v.x
  have hpy := pn_unscale_phi v.y
  omega

/-- Unlike a depth-based estimate, this proves a polynomial *magnitude*
    bound from a geometric time-coordinate upper bound. It permits
    polynomial-time finite enumeration of all candidate centers in the
    entire constant-height strip, rather than needing a quantitative
    analytic greedy contraction theorem. -/
theorem center_radius_coeff {v : Vec} {M : Nat} (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) (hK : (v.k.sub ⟨M,0⟩).positive=false) :
    vn v≤100*(M+2)*(M+2) := by
  have hk := center_time_coeff (show 0≤(M:Int) by omega) hv hp hK
  have hk' : pn v.k≤2*(M+2) := by omega
  have hs := center_spatial_bound hv
  have hsq := Nat.mul_le_mul hk' hk'
  have he : (2*(M+2))*(2*(M+2))=4*((M+2)*(M+2)) := by
    rw [show (4:Nat)=2*2 by decide]; ac_rfl
  rw [he] at hsq
  have hm := Nat.mul_le_mul_right (M+2) (show 1≤M+2 by omega)
  simp only [Nat.one_mul] at hm
  unfold vn
  rw [Nat.mul_assoc]
  omega

end HyperbolicBugma.DistanceCoefficient
