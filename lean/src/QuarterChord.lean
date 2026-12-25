import RationalDisk

namespace HyperbolicBugma.QuarterChord
open HyperbolicBugma.RationalDisk HyperbolicBugma.BoxSeparation

def rot (p : CirclePoint) : CirclePoint :=
  ⟨-p.y,p.x,p.d,p.dpos,by have h:=p.onCircle; simpa [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.add_comm] using h⟩
def opposite (p : CirclePoint) : CirclePoint := rot (rot p)

theorem rot_chord (p r : CirclePoint) : circleChord (rot p) (rot r)=circleChord p r := by
  unfold circleChord rot
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_sub,Int.neg_neg,Int.add_comm]
  have he : -(p.y*r.d) - -(r.y*p.d)=-(p.y*r.d-r.y*p.d) := by omega
  rw [he,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.add_comm]

theorem chord_symm (p r : CirclePoint) : circleChord p r=circleChord r p := by
  unfold circleChord
  have he (a b : Int) : a-b=-(b-a) := by omega
  rw [he (p.x*r.d) (r.x*p.d),he (p.y*r.d) (r.y*p.d)]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]

theorem qden_bound (a b : Int) (ha : 0≤a) (hab : a≤b) :
    a*a+b*b≤2*(b*b) := by
  have h:=Int.mul_self_le_mul_self ha hab
  omega

theorem sameQuarter_lower (a b c e : Int) (hb : 0<b) (he : 0<e)
    (ha : 0≤a) (hab : a≤b) (hc : 0≤c) (hce : c≤e) :
    (a*e-c*b)*(a*e-c*b)*((firstQuadrant a b hb).d*(firstQuadrant c e he).d)*
      ((firstQuadrant a b hb).d*(firstQuadrant c e he).d)≤
      b*b*(e*e)*circleChord (firstQuadrant a b hb) (firstQuadrant c e he) := by
  let A:=a*a+b*b
  let C:=c*c+e*e
  let D:= (a*e-c*b)*(a*e-c*b)
  have hA := qden_bound a b ha hab
  have hC := qden_bound c e hc hce
  have hCpos : 0<C := by unfold C; have h:=square_nonneg c; have h' := Int.mul_pos he he; omega
  have hM1 := Int.mul_le_mul_of_nonneg_right hA (by omega : 0≤C)
  change A*C≤2*(b*b)*C at hM1
  have hM2 := Int.mul_le_mul_of_nonneg_left hC (show 0≤2*(b*b) by have :=square_nonneg b; omega)
  change 2*(b*b)*C≤2*(b*b)*(2*(e*e)) at hM2
  have hM:=Int.le_trans hM1 hM2
  rw [show 2*(b*b)*(2*(e*e))=4*(b*b)*(e*e) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at hM
  have hD : 0≤D := square_nonneg _
  have hAC:=Int.mul_nonneg (show 0≤A by unfold A; exact Int.add_nonneg (square_nonneg _) (square_nonneg _)) (show 0≤C by omega)
  have hMul := Int.mul_le_mul_of_nonneg_right hM (Int.mul_nonneg hD hAC)
  have hden1 : (firstQuadrant a b hb).d=A := by unfold firstQuadrant A; simp [Int.add_comm]
  have hden2 : (firstQuadrant c e he).d=C := by unfold firstQuadrant C; simp [Int.add_comm]
  rw [hden1,hden2,quadrant_chord]
  change D*(A*C)*(A*C)≤b*b*(e*e)*(4*(a*e-c*b)*(a*e-c*b)*A*C)
  have hl : D*(A*C)*(A*C)=A*C*(D*(A*C)) := by ac_rfl
  have hr : b*b*(e*e)*(4*(a*e-c*b)*(a*e-c*b)*A*C)=4*(b*b)*(e*e)*(D*(A*C)) := by unfold D; ac_rfl
  rw [hl,hr]; exact hMul

theorem first_x_lower (a b : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b) :
    (b-a)*(b*b+a*a)≤b*(b*b-a*a) := by
  have h:=Int.mul_nonneg (Int.mul_nonneg (show 0≤b-a by omega) ha) (show 0≤b-a by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at h ⊢
  omega

theorem first_y_lower (a b : Int) (ha : 0≤a) (hab : a≤b) :
    a*(b*b+a*a)≤b*(2*a*b) := by
  have hs:=Int.mul_self_le_mul_self ha hab
  have h:=Int.mul_le_mul_of_nonneg_left hs ha
  have ht (x : Int) : 2*x=x+x := by omega
  simp only [ht,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at h ⊢
  omega

/-- For adjacent quadrants in a forward cyclic angular parameter, the
    horizontal chord component alone controls the circular parameter
    gap, with coefficient one. -/
theorem adjacentQuarter_lower (a b c e : Int) (hb : 0<b) (he : 0<e)
    (ha : 0≤a) (hab : a≤b) (hc : 0≤c) (hce : c≤e) :
    let u:=firstQuadrant a b hb
    let v:=rot (firstQuadrant c e he)
    (((b-a)*e+c*b)*(u.d*v.d))*(((b-a)*e+c*b)*(u.d*v.d))≤
      (b*e)*(b*e)*circleChord u v := by
  dsimp only
  let u:=firstQuadrant a b hb
  let v:=rot (firstQuadrant c e he)
  let L:=((b-a)*e+c*b)*(u.d*v.d)
  let X:=u.x*v.d-v.x*u.d
  have hu := first_x_lower a b hb ha hab
  have hv := first_y_lower c e hc hce
  have hD1 : 0<u.d := u.dpos
  have hD2 : 0<v.d := v.dpos
  have h1 := Int.mul_le_mul_of_nonneg_right hu (Int.mul_nonneg (by omega : 0≤e) (by omega : 0≤v.d))
  have h2 := Int.mul_le_mul_of_nonneg_right hv (Int.mul_nonneg (by omega : 0≤b) (by omega : 0≤u.d))
  change (b-a)*u.d*(e*v.d)≤b*u.x*(e*v.d) at h1
  change c*v.d*(b*u.d)≤e*(2*c*e)*(b*u.d) at h2
  have hvx : -v.x=2*c*e := by unfold v rot firstQuadrant; simp
  rw [←hvx] at h2
  have hL : L≤(b*e)*X := by
    unfold L X
    rw [Int.add_mul,Int.mul_sub,show (b-a)*e*(u.d*v.d)=(b-a)*u.d*(e*v.d) by ac_rfl,
      show c*b*(u.d*v.d)=c*v.d*(b*u.d) by ac_rfl,
      show b*e*(u.x*v.d)=b*u.x*(e*v.d) by ac_rfl,
      show b*e*(v.x*u.d)=-(e*(-v.x)*(b*u.d)) by simp [Int.mul_neg,Int.neg_mul,Int.neg_neg]; ac_rfl]
    omega
  have hLpos : 0≤L := Int.mul_nonneg
    (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg hc (by omega)))
    (Int.mul_nonneg (by omega) (by omega))
  have hsq:=Int.mul_self_le_mul_self hLpos hL
  have heq : (b*e*X)*(b*e*X)=(b*e)*(b*e)*(X*X) := by ac_rfl
  rw [heq] at hsq
  change L*L≤(b*e)*(b*e)*circleChord u v
  unfold circleChord
  change L*L≤(b*e)*(b*e)*(X*X+(u.y*v.d-v.y*u.d)*(u.y*v.d-v.y*u.d))
  rw [Int.mul_add]
  have hn:=Int.mul_nonneg (square_nonneg (b*e)) (square_nonneg (u.y*v.d-v.y*u.d))
  omega

end HyperbolicBugma.QuarterChord
