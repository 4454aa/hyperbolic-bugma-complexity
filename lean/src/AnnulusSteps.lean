import AngularMetric
import QuarterChord

namespace HyperbolicBugma.AnnulusSteps
open HyperbolicBugma.RationalDisk HyperbolicBugma.RadialMetric HyperbolicBugma.AngularMetric
open HyperbolicBugma.QuarterChord HyperbolicBugma.RationalHyperboloid HyperbolicBugma.BoxSeparation

theorem radial_same_angle_step (u : CirclePoint) (R : Int) (hR : 1≤R) :
    2*hnum (cayley (radial u R hR)) (cayley (radial u (R+1) (by omega)))≤
      4*hden (cayley (radial u R hR)) (cayley (radial u (R+1) (by omega))) := by
  apply disk_close
  rw [radial_chord,radial_gap_product]
  have hc : circleChord u u=0 := by simp [circleChord]
  rw [hc]
  simp only [Int.mul_zero,Int.add_zero]
  let D:=u.d*u.d*(u.d*u.d)
  have hD : 0≤D := square_nonneg _
  have hr := Int.mul_le_mul_of_nonneg_right hR (show 0≤R+1 by omega)
  simp only [Int.one_mul] at hr
  have h8 : 8≤16*R*(R+1) := by
    rw [show 16*R*(R+1)=16*(R*(R+1)) by ac_rfl]
    omega
  have hh := Int.mul_le_mul_of_nonneg_right h8 hD
  rw [show R-(R+1) = -1 by omega]
  change 2*(4*(-1)*(-1)*(u.d*u.d)*(u.d*u.d))≤_
  have he : (2:Int)*(4*(-1)*(-1)*(u.d*u.d)*(u.d*u.d))=8*D := by unfold D; simp only [Int.mul_assoc,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_one,Int.one_mul]; rw [←Int.mul_assoc 2 4]; rfl
  rw [he]; exact hh

theorem same_quarter_unit_step (R a b : Int) (hR : 1≤R) (hb : 0<b) (hbR : R≤b)
    (ha : 0≤a) (ha' : a+1≤b) :
    2*hnum (cayley (radial (firstQuadrant a b hb) R hR))
      (cayley (radial (firstQuadrant (a+1) b hb) R hR))≤
    4*hden (cayley (radial (firstQuadrant a b hb) R hR))
      (cayley (radial (firstQuadrant (a+1) b hb) R hR)) := by
  apply disk_close
  let u:=firstQuadrant a b hb
  let v:=firstQuadrant (a+1) b hb
  let D:=u.d*v.d
  have hD : 0<D := Int.mul_pos u.dpos v.dpos
  have huD : b*b≤u.d := by
    unfold u firstQuadrant
    have ha2:=square_nonneg a
    simp
    omega
  have hvD : b*b≤v.d := by
    unfold v firstQuadrant
    have ha2:=square_nonneg (a+1)
    simp
    omega
  have hB2:=Int.mul_self_le_mul_self (by omega : 0≤R) hbR
  have hbb:=square_nonneg b
  have hD0 := Int.le_trans (Int.mul_le_mul_of_nonneg_right huD hbb)
    (Int.mul_le_mul_of_nonneg_left hvD (show 0≤u.d by have :=u.dpos; omega))
  change b*b*(b*b)≤D at hD0
  have hR2 := square_nonneg R
  have hMin := Int.mul_le_mul_of_nonneg_right hB2 hR2
  have hMin2 := Int.mul_le_mul_of_nonneg_left hB2 hbb
  have hMin3 : R*R*(R*R)≤D := Int.le_trans (Int.le_trans hMin hMin2) hD0
  have hRad : 0≤R*R-1 := by
    have hh:=Int.mul_le_mul_of_nonneg_right hR (show 0≤R by omega)
    simp only [Int.one_mul] at hh
    omega
  have hRad2:=Int.mul_self_le_mul_self hRad (show R*R-1≤R*R by omega)
  have hRad3:=Int.le_trans hRad2 hMin3
  have hC : circleChord u v=4*(b*b)*D := by
    unfold u v
    rw [quadrant_chord,show a*b-(a+1)*b= -b by simp [Int.add_mul]; omega]
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
    change 4*b*b*(a*a+b*b)*((a+1)*(a+1)+b*b)=4*(b*b)*D
    unfold D u v firstQuadrant
    dsimp only
    rw [Int.add_comm (b*b) (a*a),Int.add_comm (b*b) ((a+1)*(a+1))]
    ac_rfl
  -- A sharper product comparison avoids division by the radial norm.
  have hRratio : (R*R-1)*(R*R-1)≤(R*R)*(b*b) :=
    Int.le_trans hRad2 (Int.mul_le_mul_of_nonneg_left hB2 hR2)
  have hDmul:=Int.mul_le_mul_of_nonneg_right hRratio (Int.mul_nonneg hbb (show 0≤D by omega))
  have hDmul2:=Int.mul_le_mul_of_nonneg_left hD0 (Int.mul_nonneg hR2 (show 0≤D by omega))
  have he1 : R*R*(b*b)*(b*b*D)=R*R*D*(b*b*(b*b)) := by ac_rfl
  rw [he1] at hDmul
  have hh:=Int.le_trans hDmul hDmul2
  change (R*R-1)*(R*R-1)*(b*b*D)≤R*R*D*D at hh
  have hh' := Int.mul_le_mul_of_nonneg_left hh (by decide : 0≤(8:Int))
  change 2*chord (radial u R hR) (radial v R hR)≤gap (radial u R hR)*gap (radial v R hR)
  rw [radial_chord,radial_gap_product,hC]
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul,Int.zero_add]
  have heL : 2*((R*R-1)*(R*R-1)*(4*(b*b)*D))=
      8*((R*R-1)*(R*R-1)*(b*b*D)) := by rw [show (8:Int)=2*4 by decide]; ac_rfl
  rw [heL]
  change 8*((R*R-1)*(R*R-1)*(b*b*D))≤16*R*R*(D*D)
  rw [show 16*R*R*(D*D)=16*(R*R*(D*D)) by ac_rfl]
  have hg:=Int.mul_nonneg (Int.mul_nonneg hR2 (show 0≤D by omega)) (show 0≤D by omega)
  rw [show R*R*D*D=R*R*(D*D) by ac_rfl] at hh'
  exact Int.le_trans hh' (Int.mul_le_mul_of_nonneg_right (by decide : (8:Int)≤16) (by simpa [Int.mul_assoc] using hg))

end HyperbolicBugma.AnnulusSteps
