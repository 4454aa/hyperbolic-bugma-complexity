import RationalHyperboloid
import ActualNearest

namespace HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.FieldMin HyperbolicBugma.ActualNearest
open HyperbolicBugma.RationalHyperboloid

def time (p : RationalPoint) : Int := p.x*p.x+p.y*p.y+p.d*p.d
def h1 (p : RationalPoint) : Int := 2*p.x*p.d
def h2 (p : RationalPoint) : Int := p.x*p.x+p.y*p.y-p.d*p.d
def fieldSample (p : RationalPoint) (n q : Int) : Vec :=
  ⟨⟨n*time p,0⟩,⟨q*h1 p,0⟩,⟨q*h2 p,0⟩⟩
def defect (n q : Int) : Phi := ⟨n*n,-(q*q)⟩
def spatial (p r : RationalPoint) : Int := h1 p*h1 r+h2 p*h2 r

theorem chart_identity (p r : RationalPoint) : time p*time r-spatial p r=2*hnum p r := by
  unfold time spatial h1 h2 hnum
  have htwo (a : Int) : 2*a=a+a := by omega
  simp only [htwo,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem field_dot (p r : RationalPoint) (n q : Int) :
    dot (fieldSample p n q) (fieldSample r n q)=
      (⟨n*n*(2*hnum p r),0⟩ : Phi).add ((defect n q).mul ⟨spatial p r,0⟩) := by
  have he:=chart_identity p r
  apply phi_ext
  · simp [dot,fieldSample,defect,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    have hm:=congrArg (fun x=>n*n*x) he
    simp only [Int.mul_sub] at hm
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hm
    omega
  · simp [dot,fieldSample,defect,spatial,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_add,Int.add_mul]
    simp only [Int.mul_add,Int.neg_add,Int.neg_mul,Int.mul_assoc]

theorem self_hnum (p : RationalPoint) : 2*hnum p p=weight p*weight p := by
  simp [hnum,weight,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem field_norm (p : RationalPoint) (n q : Int) :
    dot (fieldSample p n q) (fieldSample p n q)=
      (⟨(n*weight p)*(n*weight p),0⟩ : Phi).add ((defect n q).mul ⟨spatial p p,0⟩) := by
  rw [field_dot,show (n*n*(2*hnum p p))=n*n*(2*hnum p p) by rfl,self_hnum]
  congr 2
  ac_rfl

theorem integer_pos (a : Int) (ha : 0<a) : (⟨a,0⟩ : Phi).positive=true := by
  simp [Phi.positive,show 0≤2*a by omega,show 0<2*a by omega]

theorem integer_nn (a : Int) (ha : 0≤a) : NN (⟨a,0⟩ : Phi) := by
  by_cases h : a=0
  · subst a; left; rfl
  · exact Or.inr (integer_pos _ (by omega))

/-- Rational upper-plane points can be represented by homogeneous integral
    field points with an explicitly isolated nonnegative normalization
    defect. No visual approximation or rounded algebraic certificate. -/
theorem sample_valid (p : RationalPoint) {n q : Int} (hn : 0<n) (hdef : NN (defect n q)) :
    (fieldSample p n q).k.positive=true ∧ NN ((dot (fieldSample p n q) (fieldSample p n q)).sub Phi.one) := by
  constructor
  · apply integer_pos
    unfold time
    have hx:=HyperbolicBugma.AddressCoefficients.intSq_nonneg p.x
    have hy:=Int.mul_pos p.ypos p.ypos
    have hd:=HyperbolicBugma.AddressCoefficients.intSq_nonneg p.d
    exact Int.mul_pos hn (by omega)
  · rw [field_norm]
    have hw:=Int.mul_pos hn (weight_pos p)
    have hsq:=Int.mul_pos hw hw
    have hsp : 0≤spatial p p := by unfold spatial; have ha:=intSq_nonneg (h1 p); have hb:=intSq_nonneg (h2 p); omega
    have h:=nn_mul hdef (integer_nn _ hsp)
    have h' := nn_add (integer_nn ((n*weight p)*(n*weight p)-1) (by omega)) h
    have he : ((⟨(n*weight p)*(n*weight p),0⟩ : Phi).add ((defect n q).mul ⟨spatial p p,0⟩)).sub Phi.one =
      (⟨(n*weight p)*(n*weight p)-1,0⟩ : Phi).add ((defect n q).mul ⟨spatial p p,0⟩) := by
      apply phi_ext <;> simp [Phi.add,Phi.sub,Phi.one] <;> omega
    rwa [he]

end HyperbolicBugma.FieldSampleApprox
