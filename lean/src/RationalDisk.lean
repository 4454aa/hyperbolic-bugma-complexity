import RationalHyperboloid

namespace HyperbolicBugma.RationalDisk
set_option maxHeartbeats 2000000
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.BoxSeparation

structure DiskPoint where
  x : Int
  y : Int
  d : Int
  dpos : 0<d
  inside : x*x+y*y<d*d

def gap (p : DiskPoint) : Int := p.d*p.d-p.x*p.x-p.y*p.y
def cayleyD (p : DiskPoint) : Int := p.x*p.x+(p.d-p.y)*(p.d-p.y)
theorem gap_pos (p : DiskPoint) : 0<gap p := by unfold gap; have h:=p.inside; omega

theorem cayleyD_pos (p : DiskPoint) : 0<cayleyD p := by
  have hx := square_nonneg p.x
  have hy := square_nonneg p.y
  have h:=p.inside
  have hd:=p.dpos
  have hne : p.d-p.y≠0 := by
    intro he
    have he' : p.d=p.y := by omega
    rw [he'] at h
    omega
  have hs := square_nonneg (p.d-p.y)
  have hp : 0<(p.d-p.y)*(p.d-p.y) := by
    by_cases hh : 0<p.d-p.y
    · exact Int.mul_pos hh hh
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  unfold cayleyD; omega

def cayley (p : DiskPoint) : RationalPoint :=
  ⟨2*p.x*p.d,gap p,cayleyD p,gap_pos p,cayleyD_pos p⟩

def chord (p r : DiskPoint) : Int :=
  (p.x*r.d-r.x*p.d)*(p.x*r.d-r.x*p.d)+
  (p.y*r.d-r.y*p.d)*(p.y*r.d-r.y*p.d)

theorem chord_nn (p r : DiskPoint) : 0≤chord p r := by
  unfold chord
  exact Int.add_nonneg (square_nonneg _) (square_nonneg _)

theorem cayley_delta (p r : DiskPoint) :
    ((cayley p).x*(cayley r).d-(cayley r).x*(cayley p).d)*
      ((cayley p).x*(cayley r).d-(cayley r).x*(cayley p).d)+
    ((cayley p).y*(cayley r).d-(cayley r).y*(cayley p).d)*
      ((cayley p).y*(cayley r).d-(cayley r).y*(cayley p).d)=
    4*chord p r*cayleyD p*cayleyD r := by
  let A:=p.x*r.d-r.x*p.d
  let B:=p.y*r.d-r.y*p.d
  let C:=p.x*r.x-(p.d-p.y)*(r.d-r.y)
  let D:=p.x*(r.d-r.y)+(p.d-p.y)*r.x
  have hx : (cayley p).x*(cayley r).d-(cayley r).x*(cayley p).d= -2*(A*C-B*D) := by
    unfold cayley cayleyD A B C D
    dsimp only
    have ht (a : Int) : 2*a=a+a := by omega
    have htNeg (a : Int) : -2*a=-(a+a) := by omega
    simp only [ht,htNeg,Int.neg_add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.neg_mul,Int.mul_neg]
    omega
  have hy : (cayley p).y*(cayley r).d-(cayley r).y*(cayley p).d= -2*(A*D+B*C) := by
    unfold cayley cayleyD gap A B C D
    dsimp only
    have ht (a : Int) : 2*a=a+a := by omega
    have htNeg (a : Int) : -2*a=-(a+a) := by omega
    simp only [ht,htNeg,Int.neg_add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.neg_mul,Int.mul_neg]
    omega
  have hm (a b c d : Int) : (a*c-b*d)*(a*c-b*d)+(a*d+b*c)*(a*d+b*c)=(a*a+b*b)*(c*c+d*d) := by
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have he : C*C+D*D=cayleyD p*cayleyD r := hm p.x (p.d-p.y) r.x (r.d-r.y)
  rw [hx,hy,
    show (-2*(A*C-B*D))*(-2*(A*C-B*D))=4*((A*C-B*D)*(A*C-B*D)) by rw [show (4:Int)=(-2)*(-2) by decide]; ac_rfl,
    show (-2*(A*D+B*C))*(-2*(A*D+B*C))=4*((A*D+B*C)*(A*D+B*C)) by rw [show (4:Int)=(-2)*(-2) by decide]; ac_rfl,
    ←Int.mul_add,hm,he]
  change 4*(chord p r*(cayleyD p*cayleyD r))=_
  ac_rfl

theorem disk_metric_num (p r : DiskPoint) :
    hnum (cayley p) (cayley r)=
      (2*gap p*gap r+4*chord p r)*(cayleyD p*cayleyD r) := by
  unfold hnum
  have h:=cayley_delta p r
  have he : 4*chord p r*cayleyD p*cayleyD r=4*chord p r*(cayleyD p*cayleyD r) := by ac_rfl
  rw [he] at h
  change 2*gap p*gap r*cayleyD p*cayleyD r+
    _+_=_
  rw [Int.add_mul]
  have h' : 2*gap p*gap r*cayleyD p*cayleyD r=2*gap p*gap r*(cayleyD p*cayleyD r) := by ac_rfl
  rw [h']
  omega

theorem disk_metric_den (p r : DiskPoint) :
    hden (cayley p) (cayley r)=2*gap p*gap r*(cayleyD p*cayleyD r) := by
  unfold hden cayley
  dsimp only
  ac_rfl

/-- Rational disk hyperbolic comparisons agree exactly with the already
    verified rational upper-plane comparisons. -/
theorem disk_far {B : Int} (p r : DiskPoint)
    (h : B*(2*gap p*gap r)<2*gap p*gap r+4*chord p r) :
    B*hden (cayley p) (cayley r)<hnum (cayley p) (cayley r) := by
  rw [disk_metric_num,disk_metric_den,←Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right h (Int.mul_pos (cayleyD_pos p) (cayleyD_pos r))

theorem disk_close (p r : DiskPoint)
    (h : 2*chord p r≤gap p*gap r) :
    2*hnum (cayley p) (cayley r)≤4*hden (cayley p) (cayley r) := by
  rw [disk_metric_num,disk_metric_den]
  rw [←Int.mul_assoc 2,←Int.mul_assoc 4]
  apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg (by have :=cayleyD_pos p; omega) (by have :=cayleyD_pos r; omega))
  rw [Int.mul_assoc 2 (gap p) (gap r)]
  omega

structure CirclePoint where
  x : Int
  y : Int
  d : Int
  dpos : 0<d
  onCircle : x*x+y*y=d*d

def firstQuadrant (a b : Int) (hb : 0<b) : CirclePoint :=
  ⟨b*b-a*a,2*a*b,b*b+a*a,
    by have hx:=Int.mul_pos hb hb; have hy:=square_nonneg a; omega,
    by
      have htwo (x : Int) : 2*x=x+x := by omega
      simp only [htwo,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      omega⟩

def circleChord (p r : CirclePoint) : Int :=
  (p.x*r.d-r.x*p.d)*(p.x*r.d-r.x*p.d)+
  (p.y*r.d-r.y*p.d)*(p.y*r.d-r.y*p.d)

theorem quadrant_chord (a b c e : Int) (hb : 0<b) (he : 0<e) :
    circleChord (firstQuadrant a b hb) (firstQuadrant c e he)=
    4*(a*e-c*b)*(a*e-c*b)*(a*a+b*b)*(c*c+e*e) := by
  unfold circleChord firstQuadrant
  dsimp only
  have htwo (x : Int) : 2*x=x+x := by omega
  have hfour (x : Int) : 4*x=x+x+x+x := by omega
  simp only [htwo,hfour,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

def radial (u : CirclePoint) (R : Int) (hR : 1≤R) : DiskPoint :=
  ⟨(R-1)*u.x,(R-1)*u.y,(R+1)*u.d,
    Int.mul_pos (by omega) u.dpos,
    by
      have he : ((R-1)*u.x)*((R-1)*u.x)+((R-1)*u.y)*((R-1)*u.y)=
          ((R-1)*(R-1))*(u.d*u.d) := by
        rw [←u.onCircle,Int.mul_add]
        ac_rfl
      rw [he,show ((R+1)*u.d)*((R+1)*u.d)=((R+1)*(R+1))*(u.d*u.d) by ac_rfl]
      apply Int.mul_lt_mul_of_pos_right _ (Int.mul_pos u.dpos u.dpos)
      simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
      omega⟩

theorem radial_gap (u : CirclePoint) (R : Int) (hR : 1≤R) :
    gap (radial u R hR)=4*R*(u.d*u.d) := by
  have h:=u.onCircle
  have htwo (x : Int) : 2*x=x+x := by omega
  have hfour (x : Int) : 4*x=x+x+x+x := by omega
  unfold gap radial
  dsimp only
  -- Keep the circle identity factored instead of expanding all coefficients.
  have he : ((R-1)*u.x)*((R-1)*u.x)+((R-1)*u.y)*((R-1)*u.y)=
      ((R-1)*(R-1))*(u.d*u.d) := by rw [←h,Int.mul_add]; ac_rfl
  rw [show ((R+1)*u.d)*((R+1)*u.d)-((R-1)*u.x)*((R-1)*u.x)-((R-1)*u.y)*((R-1)*u.y)=
    ((R+1)*u.d)*((R+1)*u.d)-(((R-1)*u.x)*((R-1)*u.x)+((R-1)*u.y)*((R-1)*u.y)) by omega,he]
  simp only [hfour,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,
    Int.mul_one,Int.one_mul]
  omega

end HyperbolicBugma.RationalDisk
