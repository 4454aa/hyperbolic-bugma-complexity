import RationalDisk

namespace HyperbolicBugma.RadialMetric
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.BoxSeparation

theorem weighted_delta (a b u v x y d : Int) (hu : u*u+v*v=d) (hx : x*x+y*y=d) :
    (a*u-b*x)*(a*u-b*x)+(a*v-b*y)*(a*v-b*y)=
      (a-b)*(a-b)*d+a*b*((u-x)*(u-x)+(v-y)*(v-y)) := by
  have he : (a*u-b*x)*(a*u-b*x)+(a*v-b*y)*(a*v-b*y)-
      a*b*((u-x)*(u-x)+(v-y)*(v-y)) =
      (a*a-a*b)*(u*u+v*v)+(b*b-a*b)*(x*x+y*y) := by
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  rw [hu,hx,←Int.add_mul] at he
  have he' : a*a-a*b+(b*b-a*b)=(a-b)*(a-b) := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm]
    omega
  rw [he'] at he
  omega

theorem radial_chord (u v : CirclePoint) (R S : Int) (hR : 1≤R) (hS : 1≤S) :
    chord (radial u R hR) (radial v S hS) =
      4*(R-S)*(R-S)*(u.d*v.d)*(u.d*v.d)+
      ((R*R-1)*(S*S-1))*circleChord u v := by
  let a:=(R-1)*(S+1)
  let b:=(S-1)*(R+1)
  let U:=u.x*v.d
  let V:=u.y*v.d
  let X:=v.x*u.d
  let Y:=v.y*u.d
  let D:=u.d*v.d*(u.d*v.d)
  have hU : U*U+V*V=D := by
    unfold U V D
    have he : (u.x*v.d)*(u.x*v.d)+(u.y*v.d)*(u.y*v.d)=(u.x*u.x+u.y*u.y)*(v.d*v.d) := by rw [Int.add_mul]; ac_rfl
    rw [he,u.onCircle]; ac_rfl
  have hX : X*X+Y*Y=D := by
    unfold X Y D
    have he : (v.x*u.d)*(v.x*u.d)+(v.y*u.d)*(v.y*u.d)=(v.x*v.x+v.y*v.y)*(u.d*u.d) := by rw [Int.add_mul]; ac_rfl
    rw [he,v.onCircle]; ac_rfl
  have he : chord (radial u R hR) (radial v S hS)=
      (a*U-b*X)*(a*U-b*X)+(a*V-b*Y)*(a*V-b*Y) := by
    unfold chord radial a b U V X Y
    dsimp only
    congr 1 <;> congr 1 <;> congr 1 <;> ac_rfl
  rw [he,weighted_delta a b U V X Y D hU hX]
  have hab : a-b=2*(R-S) := by
    unfold a b
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_one,Int.one_mul]
    omega
  have hab' : a*b=(R*R-1)*(S*S-1) := by
    unfold a b
    rw [show (R-1)*(S+1)*((S-1)*(R+1))=((R-1)*(R+1))*((S-1)*(S+1)) by ac_rfl]
    congr 1 <;> simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul] <;> omega
  rw [hab,hab']
  change (2*(R-S))*(2*(R-S))*D+((R*R-1)*(S*S-1))*circleChord u v=_
  unfold D
  rw [show (4:Int)=2*2 by decide]
  ac_rfl

theorem radial_gap_product (u v : CirclePoint) (R S : Int) (hR : 1≤R) (hS : 1≤S) :
    gap (radial u R hR)*gap (radial v S hS)=16*R*S*((u.d*v.d)*(u.d*v.d)) := by
  rw [radial_gap,radial_gap,show (16:Int)=4*4 by decide]
  ac_rfl

theorem circleChord_nn (u v : CirclePoint) : 0≤circleChord u v := by
  unfold circleChord
  exact Int.add_nonneg (square_nonneg _) (square_nonneg _)

theorem radial_chord_radial_lower (u v : CirclePoint) (R S : Int) (hR : 1≤R) (hS : 1≤S) :
    4*(R-S)*(R-S)*(u.d*v.d)*(u.d*v.d)≤chord (radial u R hR) (radial v S hS) := by
  rw [radial_chord]
  have hR2:=Int.mul_le_mul_of_nonneg_right hR (by omega : 0≤R)
  have hS2:=Int.mul_le_mul_of_nonneg_right hS (by omega : 0≤S)
  simp only [Int.one_mul] at hR2 hS2
  have hh:=Int.mul_nonneg (Int.mul_nonneg (show 0≤R*R-1 by omega) (show 0≤S*S-1 by omega)) (circleChord_nn u v)
  omega

/-- If two radial dyadic positions differ by a sufficiently large ratio,
    their angular choices are irrelevant: they have a certified lower
    bound in hyperbolic distance. -/
theorem radial_ratio_far (u v : CirclePoint) (R S B : Int)
    (hR : 1≤R) (hS : 1≤S) (hB : 1≤B) (hRatio : 16*B*S≤R) :
    B*hden (cayley (radial u R hR)) (cayley (radial v S hS))<
      hnum (cayley (radial u R hR)) (cayley (radial v S hS)) := by
  apply disk_far
  let D:= (u.d*v.d)*(u.d*v.d)
  have hD : 0<D := Int.mul_pos (Int.mul_pos u.dpos v.dpos) (Int.mul_pos u.dpos v.dpos)
  have hBS := Int.mul_le_mul_of_nonneg_right hB (by omega : 0≤S)
  simp only [Int.one_mul] at hBS
  have h16 : 16*(B*S)≤R := by rwa [Int.mul_assoc] at hRatio
  have hle : R≤2*(R-S) := by omega
  have hsq:=Int.mul_self_le_mul_self (by omega : 0≤R) hle
  rw [show (2*(R-S))*(2*(R-S))=4*((R-S)*(R-S)) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at hsq
  have hmul:=Int.mul_le_mul_of_nonneg_left h16 (by omega : 0≤R)
  rw [show R*(16*(B*S))=16*(B*(R*S)) by ac_rfl] at hmul
  have hRS := Int.mul_pos (by omega : 0<R) (by omega : 0<S)
  have hBRS := Int.mul_pos (by omega : 0<B) hRS
  have h1 : 32*(B*(R*S))<16*((R-S)*(R-S)) := by omega
  have h2:=Int.mul_lt_mul_of_pos_right h1 hD
  have hch:=radial_chord_radial_lower u v R S hR hS
  have h3:=Int.mul_le_mul_of_nonneg_left hch (by decide : 0≤(4:Int))
  rw [show 4*(4*(R-S)*(R-S)*(u.d*v.d)*(u.d*v.d))=16*((R-S)*(R-S))*D by
    unfold D; rw [show (16:Int)=4*4 by decide]; ac_rfl] at h3
  have hgap:=radial_gap_product u v R S hR hS
  change gap (radial u R hR)*gap (radial v S hS)=16*R*S*D at hgap
  have hgap2 : 2*gap (radial u R hR)*gap (radial v S hS)=32*(R*S)*D := by
    rw [Int.mul_assoc,hgap,show (32:Int)=2*16 by decide]; ac_rfl
  rw [hgap2,show B*(32*(R*S)*D)=32*(B*(R*S))*D by ac_rfl]
  have hG:=Int.mul_pos (Int.mul_pos (by decide : 0<(32:Int)) hRS) hD
  omega

end HyperbolicBugma.RadialMetric
