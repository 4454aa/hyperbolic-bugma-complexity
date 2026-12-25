import RadialMetric

namespace HyperbolicBugma.AngularMetric
open HyperbolicBugma.RationalDisk HyperbolicBugma.RadialMetric HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.BoxSeparation

theorem radial_chord_angular_lower (u v : CirclePoint) (R S : Int) (hR : 1≤R) (hS : 1≤S) :
    ((R*R-1)*(S*S-1))*circleChord u v≤chord (radial u R hR) (radial v S hS) := by
  rw [radial_chord]
  have h1:=square_nonneg (R-S)
  have h2:=square_nonneg (u.d*v.d)
  have h:=Int.mul_nonneg (Int.mul_nonneg (by decide : 0≤(4:Int)) h1) h2
  have he : 4*((R-S)*(R-S))*((u.d*v.d)*(u.d*v.d))=4*(R-S)*(R-S)*(u.d*v.d)*(u.d*v.d) := by ac_rfl
  rw [he] at h
  omega

/-- The angular exclusion bound at large rational radial parameters.
    The only angular datum is a squared chord lower bound with common
    integer denominator.  All constants and comparisons are algebraic. -/
theorem radial_angular_far (u v : CirclePoint) (R S B C : Int)
    (hR : 2≤R) (hS : 2≤S) (hB : 1≤B) (hC : 1≤C)
    (hangle : (u.d*v.d)*(u.d*v.d)≤C*circleChord u v)
    (hrad : 64*B*C≤R*S) :
    B*hden (cayley (radial u R (by omega))) (cayley (radial v S (by omega)))<
      hnum (cayley (radial u R (by omega))) (cayley (radial v S (by omega))) := by
  apply disk_far
  let D:=(u.d*v.d)*(u.d*v.d)
  have hD : 0<D := Int.mul_pos (Int.mul_pos u.dpos v.dpos) (Int.mul_pos u.dpos v.dpos)
  have hR2:=Int.mul_le_mul_of_nonneg_right hR (by omega : 0≤R)
  have hS2:=Int.mul_le_mul_of_nonneg_right hS (by omega : 0≤S)
  have hfR : R*R≤2*(R*R-1) := by omega
  have hfS : S*S≤2*(S*S-1) := by omega
  have hM1:=Int.mul_le_mul_of_nonneg_right hfR (show 0≤S*S from square_nonneg S)
  have hM2:=Int.mul_le_mul_of_nonneg_left hfS (show 0≤2*(R*R-1) by omega)
  have hM:=Int.le_trans hM1 hM2
  rw [show R*R*(S*S)=(R*S)*(R*S) by ac_rfl,
    show 2*(R*R-1)*(2*(S*S-1))=4*((R*R-1)*(S*S-1)) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at hM
  have hDC:=Int.mul_le_mul_of_nonneg_right hM (show 0≤D by omega)
  have hrad2:=Int.mul_le_mul_of_nonneg_left hangle (show 0≤4*((R*R-1)*(S*S-1)) by
    exact Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega)))
  have hAC:=Int.le_trans hDC hrad2
  have h3:=Int.mul_le_mul_of_nonneg_left (radial_chord_angular_lower u v R S (by omega) (by omega))
    (by omega : 0≤4*C)
  rw [show 4*((R*R-1)*(S*S-1))*(C*circleChord u v)=
    4*C*(((R*R-1)*(S*S-1))*circleChord u v) by ac_rfl] at hAC
  have h4 := Int.le_trans hAC h3
  have hRS := Int.mul_pos (by omega : 0<R) (by omega : 0<S)
  have hBRC := Int.mul_pos (Int.mul_pos (by omega : 0<B) (by omega : 0<C)) hRS
  have hbig:=Int.mul_le_mul_of_nonneg_right hrad (show 0≤R*S by omega)
  have he : 64*B*C*(R*S)=64*((B*C)*(R*S)) := by ac_rfl
  rw [he] at hbig
  have hstrict : 32*((B*C)*(R*S))<(R*S)*(R*S) := by omega
  have hstrictD:=Int.mul_lt_mul_of_pos_right hstrict hD
  have hstrict2:=Int.lt_of_lt_of_le hstrictD h4
  have hgap := radial_gap_product u v R S (by omega) (by omega)
  change gap (radial u R (by omega))*gap (radial v S (by omega))=16*R*S*D at hgap
  have hg2 : 2*gap (radial u R (by omega))*gap (radial v S (by omega))=32*(R*S)*D := by
    rw [Int.mul_assoc,hgap,show (32:Int)=2*16 by decide]; ac_rfl
  rw [hg2]
  have hLeft : 32*(B*C*(R*S))*D=(B*(32*(R*S)*D))*C := by ac_rfl
  have hRight : 4*C*chord (radial u R (by omega)) (radial v S (by omega))=
      (4*chord (radial u R (by omega)) (radial v S (by omega)))*C := by ac_rfl
  rw [hLeft,hRight] at hstrict2
  have hh:=Int.lt_of_mul_lt_mul_right hstrict2 (by omega : 0≤C)
  have hpos:=Int.mul_pos (Int.mul_pos (by decide : 0<(32:Int)) hRS) hD
  omega

end HyperbolicBugma.AngularMetric
