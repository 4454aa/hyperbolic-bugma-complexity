import CyclicChord

namespace HyperbolicBugma.CyclicGap
open HyperbolicBugma.RationalDisk HyperbolicBugma.QuarterChord HyperbolicBugma.CyclicChord HyperbolicBugma.BoxSeparation

theorem chord_nonneg (p r : CirclePoint) : 0≤circleChord p r := by
  unfold circleChord
  exact Int.add_nonneg (square_nonneg _) (square_nonneg _)

theorem double_rhs {x b : Int} {p r : CirclePoint} (h : x≤b*b*circleChord p r) :
    x≤2*(b*b)*circleChord p r := by
  have hh:=Int.mul_nonneg (square_nonneg b) (chord_nonneg p r)
  rw [Int.mul_assoc 2]
  omega

theorem wrap_chord (u v : CirclePoint) : circleChord u (rotate 3 v)=circleChord v (rot u) := by
  rw [←rotate_chord 1 u (rotate 3 v),←rotate_add,show 1+3=4 from rfl,rotate_four,chord_symm]
  rfl

/-- Circular parameter distance lower bound for rational four-quadrant
    circle parametrization.  Angles use the integer numerator j*b+a,
    with quarter index j; the Euclidean chord has a conservative
    normalized square lower bound g²/(2b²). -/
theorem circular_chord (j k : Nat) (hjk : j≤k) (hk : k<4)
    (a c b g : Int) (hb : 0<b) (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hcb : c≤b) (hg : 0≤g)
    (hgap : g≤((k-j:Nat):Int)*b+c-a)
    (hwrap : g≤4*b-(((k-j:Nat):Int)*b+c-a)) :
    let u:=rotate j (firstQuadrant a b hb)
    let v:=rotate k (firstQuadrant c b hb)
    g*g*(u.d*v.d)*(u.d*v.d)≤2*(b*b)*circleChord u v := by
  dsimp only
  let d:=k-j
  have hd : d<4 := by unfold d; omega
  have hkj : k=j+d := by unfold d; omega
  rw [hkj,rotate_add,rotate_chord,rotate_d,rotate_d,rotate_d]
  change g*g*((firstQuadrant a b hb).d*(firstQuadrant c b hb).d)*
      ((firstQuadrant a b hb).d*(firstQuadrant c b hb).d)≤
      2*(b*b)*circleChord (firstQuadrant a b hb) (rotate d (firstQuadrant c b hb))
  have hcases : d=0∨d=1∨d=2∨d=3 := by omega
  change g≤(d:Int)*b+c-a at hgap
  change g≤4*b-((d:Int)*b+c-a) at hwrap
  rcases hcases with he|he|he|he
  · rw [he] at hgap ⊢
    have hg' : g≤c-a := by simp at hgap; omega
    exact double_rhs (delta_lower_same a c b g hb ha hab hc hcb hg hg')
  · rw [he] at hgap ⊢
    have hg' : g≤b+c-a := by simp at hgap; omega
    have h:=delta_lower_adjacent a c b g hb ha hab hc hcb hg hg'
    change g*g*((firstQuadrant a b hb).d*(firstQuadrant c b hb).d)*
      ((firstQuadrant a b hb).d*(firstQuadrant c b hb).d)≤
      b*b*circleChord (firstQuadrant a b hb) (rotate 1 (firstQuadrant c b hb)) at h
    exact double_rhs h
  · rw [he] at hgap hwrap ⊢
    have hg' : g≤2*b := by simp at hgap hwrap; omega
    have h:=delta_lower_opposite a c b g hb ha hab hc hcb hg hg'
    exact h
  · rw [he] at hwrap ⊢
    rw [wrap_chord]
    have hg' : g≤b+a-c := by simp at hwrap; omega
    have h:=delta_lower_adjacent c a b g hb hc hcb ha hab hg hg'
    change g*g*((firstQuadrant c b hb).d*(firstQuadrant a b hb).d)*
      ((firstQuadrant c b hb).d*(firstQuadrant a b hb).d)≤
      b*b*circleChord (firstQuadrant c b hb) (rot (firstQuadrant a b hb)) at h
    rw [Int.mul_comm (firstQuadrant c b hb).d (firstQuadrant a b hb).d] at h
    exact double_rhs h

end HyperbolicBugma.CyclicGap
