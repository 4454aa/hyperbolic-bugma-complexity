import AnnulusAngle
namespace HyperbolicBugma.GeneralAnnulusSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.CyclicChord HyperbolicBugma.CyclicGap
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.AngularMetric HyperbolicBugma.QuarterChord HyperbolicBugma.BoxSeparation HyperbolicBugma.AnnulusAngle
theorem rational_angle_far_general (a c b g R S B : Int) (hb : 0<b) (hg : 0<g)
    (hlo : g≤c-a) (hhi : c-a≤4*b-g) (hgap : b≤1000000*g)
    (hR : 2≤R) (hS : 2≤S) (hB : 1≤B) (hm : 64*B*2000000000000≤R*S) :
    B*hden (cayley (radial (angle a b hb) R (by omega))) (cayley (radial (angle c b hb) S (by omega)))<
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
  exact radial_angular_far u v R S B 2000000000000 hR hS hB (by decide) hChord hm

end HyperbolicBugma.GeneralAnnulusSeparation
