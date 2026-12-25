import QuarterChord

namespace HyperbolicBugma.CyclicChord
open HyperbolicBugma.RationalDisk HyperbolicBugma.QuarterChord HyperbolicBugma.BoxSeparation

def rotate : Nat→CirclePoint→CirclePoint
  | 0,p=>p
  | j+1,p=>rot (rotate j p)

theorem rotate_chord (j : Nat) (p r : CirclePoint) :
    circleChord (rotate j p) (rotate j r)=circleChord p r := by
  induction j with
  | zero => rfl
  | succ j ih => change circleChord (rot (rotate j p)) (rot (rotate j r))=_; rw [rot_chord,ih]

theorem rotate_d (j : Nat) (p : CirclePoint) : (rotate j p).d=p.d := by
  induction j with
  | zero=>rfl
  | succ j ih=>exact ih

theorem rotate_add (i j : Nat) (p : CirclePoint) : rotate (i+j) p=rotate i (rotate j p) := by
  induction i with
  | zero=>simp [rotate]
  | succ i ih=>
    rw [Nat.succ_add]
    change rot (rotate (i+j) p)=rot (rotate i (rotate j p))
    rw [ih]

theorem rotate_four (p : CirclePoint) : rotate 4 p=p := by
  cases p
  simp [rotate,rot,Int.neg_neg]

theorem rotate_mod (j : Nat) (p : CirclePoint) : rotate (j+4) p=rotate j p := by
  rw [rotate_add,rotate_four]

theorem delta_lower_same (a c b g : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hcb : c≤b) (hg : 0≤g) (hgap : g≤c-a) :
    let u:=firstQuadrant a b hb
    let v:=firstQuadrant c b hb
    g*g*(u.d*v.d)*(u.d*v.d)≤b*b*circleChord u v := by
  dsimp only
  let u:=firstQuadrant a b hb
  let v:=firstQuadrant c b hb
  let D:=u.d*v.d*(u.d*v.d)
  have h := sameQuarter_lower a b c b hb hb ha hab hc hcb
  change (a*b-c*b)*(a*b-c*b)*(u.d*v.d)*(u.d*v.d)≤b*b*(b*b)*circleChord u v at h
  have he : (a*b-c*b)*(a*b-c*b)=b*b*((c-a)*(c-a)) := by
    rw [←Int.sub_mul,show a-c=-(c-a) by omega]
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
    ac_rfl
  rw [he] at h
  have he' : b*b*((c-a)*(c-a))*(u.d*v.d)*(u.d*v.d)=(b*b)*(((c-a)*(c-a))*D) := by unfold D; ac_rfl
  rw [he',Int.mul_assoc (b*b)] at h
  have hb2:=Int.mul_pos hb hb
  have h' := Int.le_of_mul_le_mul_left h hb2
  have hsq := Int.mul_self_le_mul_self hg hgap
  have hD : 0≤D := square_nonneg _
  have hh:=Int.mul_le_mul_of_nonneg_right hsq hD
  have hfin:=Int.le_trans hh h'
  change g*g*(u.d*v.d)*(u.d*v.d)≤_
  rw [Int.mul_assoc (g*g)]
  exact hfin

theorem delta_lower_adjacent (a c b g : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hcb : c≤b) (hg : 0≤g) (hgap : g≤b+c-a) :
    let u:=firstQuadrant a b hb
    let v:=rot (firstQuadrant c b hb)
    g*g*(u.d*v.d)*(u.d*v.d)≤b*b*circleChord u v := by
  dsimp only
  let u:=firstQuadrant a b hb
  let v:=rot (firstQuadrant c b hb)
  let D:=u.d*v.d*(u.d*v.d)
  have h := adjacentQuarter_lower a b c b hb hb ha hab hc hcb
  change (((b-a)*b+c*b)*(u.d*v.d))*(((b-a)*b+c*b)*(u.d*v.d))≤(b*b)*(b*b)*circleChord u v at h
  rw [show (b-a)*b+c*b=(b+c-a)*b by simp [Int.add_mul,Int.sub_mul]; omega] at h
  have he : ((b+c-a)*b*(u.d*v.d))*((b+c-a)*b*(u.d*v.d))=(b*b)*(((b+c-a)*(b+c-a))*D) := by unfold D; ac_rfl
  rw [he,Int.mul_assoc (b*b)] at h
  have h' := Int.le_of_mul_le_mul_left h (Int.mul_pos hb hb)
  have hh:=Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self hg hgap) (square_nonneg (u.d*v.d))
  change g*g*(u.d*v.d)*(u.d*v.d)≤_
  rw [Int.mul_assoc (g*g)]
  exact Int.le_trans hh h'

theorem first_nonneg (a b : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b) :
    0≤(firstQuadrant a b hb).x ∧ 0≤(firstQuadrant a b hb).y := by
  constructor
  · change 0≤b*b-a*a
    have h:=Int.mul_self_le_mul_self ha hab
    omega
  · change 0≤2*a*b
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) ha) (by omega)

theorem opposite_lower (a c b : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hcb : c≤b) :
    let u:=firstQuadrant a b hb
    let v:=firstQuadrant c b hb
    2*(u.d*v.d)*(u.d*v.d)≤circleChord u (rotate 2 v) := by
  dsimp only
  let u:=firstQuadrant a b hb
  let v:=firstQuadrant c b hb
  let D:=u.d*v.d*(u.d*v.d)
  have hu:=first_nonneg a b hb ha hab
  have hv:=first_nonneg c b hb hc hcb
  have h1 : (u.x*v.d)*(u.x*v.d)+(u.y*v.d)*(u.y*v.d)=D := by
    rw [show (u.x*v.d)*(u.x*v.d)+(u.y*v.d)*(u.y*v.d)=(u.x*u.x+u.y*u.y)*(v.d*v.d) by rw [Int.add_mul]; ac_rfl,u.onCircle]
    unfold D; ac_rfl
  have h2 : (v.x*u.d)*(v.x*u.d)+(v.y*u.d)*(v.y*u.d)=D := by
    rw [show (v.x*u.d)*(v.x*u.d)+(v.y*u.d)*(v.y*u.d)=(v.x*v.x+v.y*v.y)*(u.d*u.d) by rw [Int.add_mul]; ac_rfl,v.onCircle]
    unfold D; ac_rfl
  have he : circleChord u (rotate 2 v)=
      2*D+2*((u.x*v.d)*(v.x*u.d)+(u.y*v.d)*(v.y*u.d)) := by
    unfold circleChord
    have hx' : (rotate 2 v).x= -v.x := rfl
    have hy' : (rotate 2 v).y= -v.y := by simp [rotate,rot]
    rw [hx',hy',rotate_d,Int.neg_mul,Int.neg_mul]
    rw [show u.x*v.d - -(v.x*u.d)=u.x*v.d+v.x*u.d by omega,
      show u.y*v.d - -(v.y*u.d)=u.y*v.d+v.y*u.d by omega]
    have hx (a b : Int) : (a+b)*(a+b)=a*a+b*b+2*(a*b) := by
      simp only [Int.mul_add,Int.add_mul,Int.mul_comm]; omega
    rw [hx,hx,show
      ((u.x*v.d)*(u.x*v.d)+(v.x*u.d)*(v.x*u.d)+2*((u.x*v.d)*(v.x*u.d)))+
      ((u.y*v.d)*(u.y*v.d)+(v.y*u.d)*(v.y*u.d)+2*((u.y*v.d)*(v.y*u.d)))=
      ((u.x*v.d)*(u.x*v.d)+(u.y*v.d)*(u.y*v.d))+((v.x*u.d)*(v.x*u.d)+(v.y*u.d)*(v.y*u.d))+
      2*((u.x*v.d)*(v.x*u.d)+(u.y*v.d)*(v.y*u.d)) by omega,h1,h2]
    omega
  rw [he]
  have hxy := Int.add_nonneg
    (Int.mul_nonneg (Int.mul_nonneg hu.1 (Int.le_of_lt v.dpos)) (Int.mul_nonneg hv.1 (Int.le_of_lt u.dpos)))
    (Int.mul_nonneg (Int.mul_nonneg hu.2 (Int.le_of_lt v.dpos)) (Int.mul_nonneg hv.2 (Int.le_of_lt u.dpos)))
  change 0≤(u.x*v.d)*(v.x*u.d)+(u.y*v.d)*(v.y*u.d) at hxy
  rw [Int.mul_assoc 2]
  change 2*D≤_
  omega

/-- The opposite-quadrant bound controls any circular parameter gap
    no larger than two full quarters. -/
theorem delta_lower_opposite (a c b g : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hcb : c≤b) (hg : 0≤g) (hgap : g≤2*b) :
    let u:=firstQuadrant a b hb
    let v:=rotate 2 (firstQuadrant c b hb)
    g*g*(u.d*v.d)*(u.d*v.d)≤2*(b*b)*circleChord u v := by
  dsimp only
  let u:=firstQuadrant a b hb
  let v:=firstQuadrant c b hb
  have h := opposite_lower a c b hb ha hab hc hcb
  change 2*(u.d*v.d)*(u.d*v.d)≤circleChord u (rotate 2 v) at h
  have hsq := Int.mul_self_le_mul_self hg hgap
  rw [show (2*b)*(2*b)=4*(b*b) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at hsq
  have hh := Int.mul_le_mul_of_nonneg_right hsq (square_nonneg (u.d*v.d))
  have hmul := Int.mul_le_mul_of_nonneg_left h (show 0≤2*(b*b) by have :=square_nonneg b; omega)
  have he : 2*(b*b)*(2*(u.d*v.d)*(u.d*v.d))=4*(b*b)*((u.d*v.d)*(u.d*v.d)) := by rw [show (4:Int)=2*2 by decide]; ac_rfl
  rw [he] at hmul
  change g*g*(u.d*(rotate 2 v).d)*(u.d*(rotate 2 v).d)≤_
  rw [rotate_d,Int.mul_assoc (g*g)]
  exact Int.le_trans hh hmul

end HyperbolicBugma.CyclicChord
