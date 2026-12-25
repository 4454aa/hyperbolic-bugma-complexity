import AnnulusSteps
import CyclicChord

namespace HyperbolicBugma.AnnulusJoins
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusSteps HyperbolicBugma.CyclicChord HyperbolicBugma.BoxSeparation

theorem disk_close_converse (p r : DiskPoint)
    (h : 2*hnum (cayley p) (cayley r)≤4*hden (cayley p) (cayley r)) :
    2*chord p r≤gap p*gap r := by
  rw [disk_metric_num,disk_metric_den,←Int.mul_assoc 2,←Int.mul_assoc 4] at h
  have hh := Int.le_of_mul_le_mul_right h (Int.mul_pos (cayleyD_pos p) (cayleyD_pos r))
  rw [Int.mul_assoc 2 (gap p) (gap r)] at hh
  omega

theorem rotated_disk_close (u v : CirclePoint) (j : Nat) (R S : Int) (hR : 1≤R) (hS : 1≤S)
    (h : 2*chord (radial u R hR) (radial v S hS)≤gap (radial u R hR)*gap (radial v S hS)) :
    2*hnum (cayley (radial (rotate j u) R hR)) (cayley (radial (rotate j v) S hS))≤
      4*hden (cayley (radial (rotate j u) R hR)) (cayley (radial (rotate j v) S hS)) := by
  apply disk_close
  rw [radial_chord,rotate_d,rotate_d,rotate_chord,←radial_chord,radial_gap_product,
    rotate_d,rotate_d,←radial_gap_product]
  exact h

theorem angular_step_rotated (j : Nat) (R a b : Int) (hR : 1≤R) (hb : 0<b) (hbR : R≤b)
    (ha : 0≤a) (ha' : a+1≤b) :
    2*hnum (cayley (radial (rotate j (firstQuadrant a b hb)) R hR))
      (cayley (radial (rotate j (firstQuadrant (a+1) b hb)) R hR))≤
    4*hden (cayley (radial (rotate j (firstQuadrant a b hb)) R hR))
      (cayley (radial (rotate j (firstQuadrant (a+1) b hb)) R hR)) :=
  rotated_disk_close _ _ j R R hR hR (disk_close_converse _ _ (same_quarter_unit_step R a b hR hb hbR ha ha'))

theorem quadrant_join_chord_zero (b : Int) (hb : 0<b) :
    circleChord (firstQuadrant b b hb) (rotate 1 (firstQuadrant 0 b hb))=0 := by
  have hr : rotate 1 (firstQuadrant 0 b hb)=HyperbolicBugma.QuarterChord.rot (firstQuadrant 0 b hb) := rfl
  rw [hr]
  unfold circleChord firstQuadrant HyperbolicBugma.QuarterChord.rot
  have htwo (x : Int) : 2*x=x+x := by omega
  simp only [Int.mul_zero,Int.zero_mul,Int.sub_self,Int.sub_zero,Int.add_zero,Int.neg_zero]
  simp only [htwo,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp

/-- The duplicated endpoint between neighboring rational quadrants
    represents exactly the same point. It may safely join two unit
    angular sample lists without a rounding discontinuity. -/
theorem angular_quadrant_join (j : Nat) (R b : Int) (hR : 1≤R) (hb : 0<b) :
    2*hnum (cayley (radial (rotate j (firstQuadrant b b hb)) R hR))
      (cayley (radial (rotate (j+1) (firstQuadrant 0 b hb)) R hR))≤
    4*hden (cayley (radial (rotate j (firstQuadrant b b hb)) R hR))
      (cayley (radial (rotate (j+1) (firstQuadrant 0 b hb)) R hR)) := by
  rw [rotate_add]
  apply rotated_disk_close
  rw [radial_chord,radial_gap_product,quadrant_join_chord_zero]
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero]
  have hD := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : 0≤(16:Int)) (by omega : 0≤R)) (by omega : 0≤R))
    (square_nonneg ((firstQuadrant b b hb).d*(rotate 1 (firstQuadrant 0 b hb)).d))
  omega

end HyperbolicBugma.AnnulusJoins
