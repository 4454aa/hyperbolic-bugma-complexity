import QuadraticOrder

namespace HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder

def conj (p : Phi) : Phi := ⟨p.a+p.b,-p.b⟩

theorem conj_add (p q : Phi) : conj (p.add q)=(conj p).add (conj q) := by
  simp [conj,Phi.add]; omega

theorem conj_sub (p q : Phi) : conj (p.sub q)=(conj p).sub (conj q) := by
  simp [conj,Phi.sub]; omega

theorem conj_mul (p q : Phi) : conj (p.mul q)=(conj p).mul (conj q) := by
  simp [conj,Phi.mul,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul]
  omega

theorem conj_involutive (p : Phi) : conj (conj p)=p := by
  apply phi_ext <;> simp [conj] <;> omega

theorem conj_ev (p : Phi) (n r : Int) : ev (conj p) n r=abA p*n-p.b*r := by
  have hA : abA (conj p)=abA p := by simp [abA,conj]; omega
  unfold ev
  rw [hA]
  simp [conj,Int.neg_mul]
  omega

theorem ev_sub_const (p : Phi) (c n r : Int) :
    ev (p.sub ⟨c,0⟩) n r=ev p n r-2*c*n := by
  simp [ev,abA,Phi.sub,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

theorem ev_neg (p : Phi) (n r : Int) : ev (pneg p) n r= -(ev p n r) := by
  simp [ev,abA,pneg,Phi.zero,Phi.sub,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul]
  omega

theorem cancel_small {n d x y : Int} (hn : 0<n) (hd : d<n)
    (h : x*n≤y*n+d) : x≤y := by
  apply Classical.byContradiction
  intro he
  have hh := Int.mul_le_mul_of_nonneg_right (show y+1≤x by omega) (show 0≤n by omega)
  rw [Int.add_mul,Int.one_mul] at hh
  omega

theorem abs_le {x m : Int} (hl : -m≤x) (hh : x≤m) : (x.natAbs:Int)≤m := by
  by_cases h : 0≤x
  · rwa [Int.natAbs_of_nonneg h]
  · rw [← Int.natAbs_neg x,Int.natAbs_of_nonneg (by omega : 0≤-x)]
    omega

/-- Exact coefficient bound from four weak numerical comparisons on
    the two quadratic embeddings. The proof uses rational brackets and
    does not assume bounds on the coefficients to establish a radius
    bound. In particular the two embeddings cannot hide large integral
    coordinates by cancellation. -/
theorem coeff_bound {p : Phi} {M : Int} (hM : 0≤M)
    (hpos : (pneg p).positive=false)
    (hhi : (p.sub ⟨M,0⟩).positive=false)
    (hchi : ((conj p).sub Phi.one).positive=false)
    (hclo : ((pneg (conj p)).sub Phi.one).positive=false) :
    (pn p:Int)≤2*(M+2) := by
  let D : Int := p.b.natAbs
  let n : Int := D+1
  let A := abA p
  let B := p.b
  have hD : 0≤D := by unfold D; omega
  have hn : 0<n := by dsimp [n]; omega
  obtain ⟨r,hr⟩ := bracket_exists hn
  have hl := nonpos_ev_upper hpos hr
  have hh := nonpos_ev_upper hhi hr
  have hch := nonpos_ev_upper hchi hr
  have hcl := nonpos_ev_upper hclo hr
  rw [ev_neg] at hl
  rw [ev_sub_const] at hh
  change ev ((conj p).sub ⟨1,0⟩) n r≤_ at hch
  change ev ((pneg (conj p)).sub ⟨1,0⟩) n r≤_ at hcl
  rw [ev_sub_const,conj_ev] at hch
  rw [ev_sub_const,ev_neg,conj_ev] at hcl
  simp only [pneg,Phi.sub,Phi.zero,Phi.one,Int.zero_sub,Int.sub_zero,conj,Int.natAbs_neg,Int.mul_one] at hl hh hch hcl
  change -(A*n+B*r)≤D at hl
  change A*n+B*r-2*M*n≤D at hh
  change A*n-B*r-2*n≤D at hch
  change -(A*n-B*r)-2*n≤D at hcl
  have hMn : 2*M*n=2*(M*n) := by ac_rfl
  rw [hMn] at hh
  have hAhi : A*n≤(M+1)*n+D := by
    rw [Int.add_mul,Int.one_mul]; omega
  have hAlo : -A*n≤1*n+D := by rw [Int.neg_mul,Int.one_mul]; omega
  have hA1 := cancel_small hn (show D<n by dsimp [n]; omega) hAhi
  have hA2 := cancel_small hn (show D<n by dsimp [n]; omega) hAlo
  have hbr := (bracket_bounds hr).1
  have hBbound : -(M+1)≤B ∧ B≤M+1 := by
    by_cases hb : 0≤B
    · have hBr : B*r≤(M+1)*n+D := by
        rw [Int.add_mul,Int.one_mul]
        omega
      have hBn := Int.mul_le_mul_of_nonneg_left (show n≤r by omega) hb
      have hh := cancel_small hn (show D<n by dsimp [n]; omega) (Int.le_trans hBn hBr)
      exact ⟨by omega,hh⟩
    · have hBr : (-B)*r≤1*n+D := by
        rw [Int.neg_mul,Int.one_mul]
        omega
      have hBn := Int.mul_le_mul_of_nonneg_left (show n≤r by omega) (show 0≤-B by omega)
      have hh := cancel_small hn (show D<n by dsimp [n]; omega) (Int.le_trans hBn hBr)
      exact ⟨by omega,by omega⟩
  have heA : A=2*p.a+p.b := rfl
  have heB : B=p.b := rfl
  have habs : (p.a.natAbs:Int)≤M+2 := abs_le (by omega) (by omega)
  have hbabs : (p.b.natAbs:Int)≤M+2 := abs_le (by omega) (by omega)
  unfold pn
  omega

end HyperbolicBugma.DistanceCoefficient
