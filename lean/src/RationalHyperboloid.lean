import BoxScale
import IdealDirections

namespace HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.Physical HyperbolicBugma.IdealDirections HyperbolicBugma.BoxSeparation

/-- A point (x/d,y/d) in the upper-half-plane chart, with integer
    numerators and positive denominator, as used by the exact sample search. -/
structure RationalPoint where
  x : Int
  y : Int
  d : Int
  ypos : 0<y
  dpos : 0<d

def qi (i : Int) : Quad := ⟨⟨i,0⟩,Phi.zero⟩
/-- 1/sqrt(phi) = (phi-1)*sqrt(phi). -/
def qsp (i : Int) : Quad := ⟨Phi.zero,⟨-i,i⟩⟩

def lift (p : RationalPoint) : QVec :=
  ⟨qi (p.x*p.x+p.y*p.y+p.d*p.d), qsp (2*p.x*p.d),
    qsp (p.x*p.x+p.y*p.y-p.d*p.d)⟩
def weight (p : RationalPoint) : Int := 2*p.y*p.d

def hnum (p q : RationalPoint) : Int :=
  2*p.y*q.y*p.d*q.d +
  (p.x*q.d-q.x*p.d)*(p.x*q.d-q.x*p.d) +
  (p.y*q.d-q.y*p.d)*(p.y*q.d-q.y*p.d)
def hden (p q : RationalPoint) : Int := 2*p.y*q.y*p.d*q.d

theorem weight_pos (p : RationalPoint) : 0<weight p :=
  Int.mul_pos (Int.mul_pos (by decide) p.ypos) p.dpos

theorem hden_pos (p q : RationalPoint) : 0<hden p q := by
  unfold hden
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) p.ypos) q.ypos) p.dpos) q.dpos

theorem qi_mul (a b : Int) : (qi a).mul (qi b)=qi (a*b) := by
  simp [qi,Quad.mul,Phi.mul,Phi.add,Phi.zero]
theorem qi_sub (a b : Int) : (qi a).sub (qi b)=qi (a-b) := by
  simp [qi,Quad.sub,Phi.sub,Phi.zero]
theorem spatial_dot (a b c e : Int) :
    (Quad.ofPhi phi).mul (((qsp a).mul (qsp b)).add ((qsp c).mul (qsp e)))=qi (a*b+c*e) := by
  simp [qsp,qi,Quad.ofPhi,Quad.mul,Quad.add,Phi.mul,Phi.add,Phi.zero,phi,
    Int.mul_neg,Int.neg_mul]
  omega

/-- The homogeneous Lorentz dot product computes precisely the
    upper-half-plane distance numerator. The identity includes different
    sampling denominators and does not perform floating-point conversion. -/
theorem lifted_dot (p q : RationalPoint) :
    qdot (lift p) (lift q)=qi (2*hnum p q) := by
  unfold qdot lift
  rw [qi_mul,spatial_dot,qi_sub]
  congr 1
  unfold hnum
  -- Normalize repeated factors without hiding the integer scalar 2.
  have htwo (a : Int) : 2*a=a+a := by omega
  simp only [htwo,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem lifted_norm (p : RationalPoint) :
    qdot (lift p) (lift p)=qi (weight p*weight p) := by
  rw [lifted_dot]
  congr 1
  simp [hnum,weight,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem weight_product (p q : RationalPoint) :
    weight p*weight q=2*hden p q := by
  unfold weight hden
  ac_rfl

theorem qi_sign_pos (i : Int) : (qi i).sign=1 ↔ 0<i := by
  by_cases h : 0<i
  · have hne : i≠0 := by omega
    simp [qi,Quad.sign,signPhi,Phi.positive,Phi.zero,h,hne,
      show 0≤2*i by omega, show 0<2*i by omega]
  · have hz := show i≤0 by omega
    by_cases he : i=0
    · subst i; decide
    · have hn : 2*i<0 := by omega
      simp [qi,Quad.sign,signPhi,Phi.positive,Phi.zero,he,h,
        show ¬0≤2*i by omega]

/-- The exact comparison on lifted original Lorentz data is literally
    the rational hyperbolic metric comparison after cancellation of
    the positive product of normalization denominators. -/
theorem far_equiv (B : Int) (p q : RationalPoint) :
    ((qdot (lift p) (lift q)).sub (qi (B*(weight p*weight q)))).sign=1
    ↔ B*hden p q<hnum p q := by
  rw [lifted_dot,weight_product]
  have h : (qi (2*hnum p q)).sub (qi (B*(2*hden p q))) =
      qi (2*hnum p q-B*(2*hden p q)) := by
    simp [qi,Quad.sub,Phi.sub,Phi.zero]
  rw [h,qi_sign_pos]
  rw [Int.mul_left_comm B 2]
  omega

/-- The previous integer-box metric certificate supplies the same strict
    comparison in the exact Lorentz address arithmetic of the game. -/
def asRational (p : Point) : RationalPoint := ⟨p.x,p.y,1,p.positive,by decide⟩

theorem box_lift_equiv {B : Int} {p q : Point} :
    FarAbove B p q ↔
    ((qdot (lift (asRational p)) (lift (asRational q))).sub
      (qi (B*(weight (asRational p)*weight (asRational q))))).sign=1 := by
  rw [far_equiv]
  simp [FarAbove,asRational,hnum,hden,numerator,denominator]

theorem actual_scaled_box_lift {Y : Int} (hY : 1≤Y) (hB : 4*(2^80)≤Y*Y)
    (h : Nat) {a b : Item} {p q : Point} (hab : ¬incident a b)
    (ha : Band (scale Y) Y (maxHeight Y h) (spacing Y h) a p)
    (hb : Band (scale Y) Y (maxHeight Y h) (spacing Y h) b q) :
      ((qdot (lift (asRational p)) (lift (asRational q))).sub
        (qi ((2^80)*(weight (asRational p)*weight (asRational q))))).sign=1 :=
  box_lift_equiv.mp (actual_scales_nonincident hY hB h hab ha hb)

end HyperbolicBugma.RationalHyperboloid
