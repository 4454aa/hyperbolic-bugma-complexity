import CyclicGap
import AngularMetric

namespace HyperbolicBugma.AnnulusAngle
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.CyclicChord HyperbolicBugma.CyclicGap
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.AngularMetric HyperbolicBugma.QuarterChord HyperbolicBugma.BoxSeparation

def qindex (a b : Int) : Nat := ((a/b)%4).toNat
def qrem (a b : Int) : Int := a%b
def angle (a b : Int) (hb : 0<b) : CirclePoint :=
  rotate (qindex a b) (firstQuadrant (qrem a b) b hb)
def reduced (a b : Int) : Int := (qindex a b:Int)*b+qrem a b

theorem qindex_bound (a b : Int) : qindex a b<4 := by
  unfold qindex
  have h:=Int.emod_nonneg (a/b) (by decide : (4:Int)≠0)
  have hh:=Int.emod_lt_of_pos (a/b) (by decide : 0<(4:Int))
  omega

theorem rem_bounds (a b : Int) (hb : 0<b) : 0≤qrem a b ∧ qrem a b<b :=
  ⟨Int.emod_nonneg a (by omega),Int.emod_lt_of_pos a hb⟩

theorem reduced_bounds (a b : Int) (hb : 0<b) : 0≤reduced a b ∧ reduced a b<4*b := by
  have hq:=qindex_bound a b
  obtain ⟨hr,hr'⟩ := rem_bounds a b hb
  have hM:=Int.mul_le_mul_of_nonneg_right (show (qindex a b:Int)≤3 by omega) (by omega : 0≤b)
  have h0:=Int.mul_nonneg (by omega : 0≤(qindex a b:Int)) (by omega : 0≤b)
  unfold reduced
  omega

theorem reduced_decomposition (a b : Int) (hb : 0<b) :
    a=reduced a b+(4*b)*((a/b)/4) := by
  have h1:=Int.ediv_add_emod a b
  have h2:=Int.ediv_add_emod (a/b) 4
  have hq : (qindex a b:Int)=(a/b)%4 := by
    unfold qindex
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  unfold reduced qrem
  rw [hq]
  have he : (4*b)*((a/b)/4)=b*(4*((a/b)/4)) := by ac_rfl
  rw [he]
  have hm:=congrArg (fun x=>b*x) h2
  change b*(4*((a/b)/4)+(a/b)%4)=b*(a/b) at hm
  rw [Int.mul_add] at hm
  rw [Int.mul_comm ((a/b)%4) b]
  have h3 : a=b*(a/b)+a%b := by omega
  omega

theorem reduced_gap (α β b g : Int) (hb : 0<b) (hg : 0<g)
    (hlo : g≤β-α) (hhi : β-α≤4*b-g) :
    (g≤reduced β b-reduced α b ∧ reduced β b-reduced α b≤4*b-g) ∨
    (g≤reduced α b-reduced β b ∧ reduced α b-reduced β b≤4*b-g) := by
  let P:=4*b
  let k:=((β/b)/4)-((α/b)/4)
  have hp : 0<P := by unfold P; omega
  obtain ⟨ha,ha'⟩:=reduced_bounds α b hb
  obtain ⟨hc,hc'⟩:=reduced_bounds β b hb
  have he : β-α=(reduced β b-reduced α b)+P*k := by
    unfold P k
    have hα:=reduced_decomposition α b hb
    have hβ:=reduced_decomposition β b hb
    rw [Int.mul_sub]
    omega
  change reduced α b<P at ha'
  change reduced β b<P at hc'
  change β-α≤P-g at hhi
  have hk : 0≤k ∧ k≤1 := by
    constructor
    · apply Classical.byContradiction
      intro hn
      have h:=Int.mul_le_mul_of_nonneg_left (show k≤-1 by omega) (show 0≤P by omega)
      simp only [Int.mul_neg,Int.mul_one] at h
      omega
    · apply Classical.byContradiction
      intro hn
      have h:=Int.mul_le_mul_of_nonneg_left (show 2≤k by omega) (show 0≤P by omega)
      rw [Int.mul_comm P 2] at h
      omega
  have hk' : k=0∨k=1 := by omega
  rcases hk' with h|h
  · rw [h,Int.mul_zero,Int.add_zero] at he
    exact Or.inl (by omega)
  · rw [h,Int.mul_one] at he
    unfold P at he
    unfold P at hhi
    exact Or.inr (by omega)

theorem reduced_order {a c b : Int} (hb : 0<b) (h : reduced a b≤reduced c b) :
    qindex a b≤qindex c b := by
  apply Classical.byContradiction
  intro hn
  have hq : (qindex c b:Int)+1≤(qindex a b:Int) := by omega
  have hm:=Int.mul_le_mul_of_nonneg_right hq (show 0≤b by omega)
  rw [Int.add_mul,Int.one_mul] at hm
  obtain ⟨ha,ha'⟩:=rem_bounds a b hb
  obtain ⟨hc,hc'⟩:=rem_bounds c b hb
  unfold reduced at h
  omega

theorem reduced_gap_chord {a c b g : Int} (hb : 0<b) (hg : 0<g)
    (h : g≤reduced c b-reduced a b ∧ reduced c b-reduced a b≤4*b-g) :
    g*g*((angle a b hb).d*(angle c b hb).d)*((angle a b hb).d*(angle c b hb).d)≤
      2*(b*b)*circleChord (angle a b hb) (angle c b hb) := by
  have hq:=reduced_order hb (by omega : reduced a b≤reduced c b)
  have hq4:=qindex_bound c b
  obtain ⟨ha,ha'⟩:=rem_bounds a b hb
  obtain ⟨hc,hc'⟩:=rem_bounds c b hb
  have he : reduced c b-reduced a b=((qindex c b-qindex a b:Nat):Int)*b+qrem c b-qrem a b := by
    unfold reduced
    have he : ((qindex c b-qindex a b:Nat):Int)=(qindex c b:Int)-(qindex a b:Int) := by omega
    rw [he,Int.sub_mul]
    omega
  rw [he] at h
  exact circular_chord _ _ hq hq4 _ _ _ _ hb ha (by omega) hc (by omega) (by omega) h.1 (by omega)

theorem angle_chord {a c b g : Int} (hb : 0<b) (hg : 0<g)
    (hlo : g≤c-a) (hhi : c-a≤4*b-g) :
    g*g*((angle a b hb).d*(angle c b hb).d)*((angle a b hb).d*(angle c b hb).d)≤
      2*(b*b)*circleChord (angle a b hb) (angle c b hb) := by
  rcases reduced_gap a c b g hb hg hlo hhi with h|h
  · exact reduced_gap_chord hb hg h
  · have hh:=reduced_gap_chord hb hg h
    rw [chord_symm (angle c b hb),Int.mul_comm (angle c b hb).d (angle a b hb).d] at hh
    exact hh

/-- Explicit rational annulus angular separation: no polar metric
    hypothesis. The angle is an unwrapped rational quarter parameter
    and the radial coordinate is the positive exponential parameter. -/
theorem rational_angle_far (a c b g R S : Int) (hb : 0<b) (hg : 0<g)
    (hlo : g≤c-a) (hhi : c-a≤4*b-g) (hgap : b≤1000000*g)
    (hR : 2^100≤R) (hS : 2^100≤S) :
    (2^80)*hden (cayley (radial (angle a b hb) R (by omega))) (cayley (radial (angle c b hb) S (by omega)))<
      hnum (cayley (radial (angle a b hb) R (by omega))) (cayley (radial (angle c b hb) S (by omega))) := by
  let u:=angle a b hb
  let v:=angle c b hb
  let D:=u.d*v.d*(u.d*v.d)
  have hD : 0≤D := square_nonneg _
  have hangle := angle_chord hb hg hlo hhi
  have hsq := Int.mul_self_le_mul_self (show 0≤b by omega) hgap
  rw [show (1000000*g)*(1000000*g)=1000000000000*(g*g) by rw [show (1000000000000:Int)=1000000*1000000 by decide]; ac_rfl] at hsq
  have h1:=Int.mul_le_mul_of_nonneg_right hsq hD
  have h2 := Int.mul_le_mul_of_nonneg_left hangle (by decide : 0≤(1000000000000:Int))
  rw [show 1000000000000*(g*g*(u.d*v.d)*(u.d*v.d))=1000000000000*(g*g)*D by unfold D; ac_rfl,
    show 1000000000000*(2*(b*b)*circleChord u v)=(b*b)*(2000000000000*circleChord u v) by
      rw [show (2000000000000:Int)=1000000000000*2 by decide]; ac_rfl] at h2
  have hChord := Int.le_of_mul_le_mul_left (Int.le_trans h1 h2) (Int.mul_pos hb hb)
  have hRS1:=Int.mul_le_mul_of_nonneg_right hR (show 0≤S by omega)
  have hRS2:=Int.mul_le_mul_of_nonneg_left hS (by decide : 0≤(2^100:Int))
  have hRS := Int.le_trans hRS2 hRS1
  have hm : 64*(2^80)*2000000000000≤R*S := by
    exact Int.le_trans (by decide : (64*(2^80)*2000000000000:Int)≤2^100*2^100) hRS
  exact radial_angular_far u v R S (2^80) 2000000000000 (by omega) (by omega) (by decide) (by decide) hChord hm

end HyperbolicBugma.AnnulusAngle
