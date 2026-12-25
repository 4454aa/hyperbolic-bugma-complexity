import OriginGuard
import SampleRadiusBound
namespace HyperbolicBugma.AnnulusRadiusBounds
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.SampleTransfer HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RationalDisk
open HyperbolicBugma.RadialMetric HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest
open HyperbolicBugma.OriginGuard HyperbolicBugma.SampleRadiusBound
set_option maxHeartbeats 1000000

theorem chart_origin_le (u : CirclePoint) (R : Int) (hR : 1≤R) :
    hnum (cayley (radial u R hR)) originChart≤R*hden (cayley (radial u R hR)) originChart := by
  let v:=firstQuadrant 0 1 (by decide)
  let p:=radial u R hR
  let r:=radial v 1 (by decide)
  let D:=u.d*v.d*(u.d*v.d)
  have hD : 0≤D:=Int.mul_nonneg (Int.mul_nonneg (by have :=u.dpos; omega) (by have :=v.dpos; omega))
    (Int.mul_nonneg (by have :=u.dpos; omega) (by have :=v.dpos; omega))
  have hgap : gap p*gap r=16*R*D := by
    unfold p r D
    rw [radial_gap_product,Int.mul_one]
  have hchord : chord p r=4*(R-1)*(R-1)*D := by
    unfold p r D
    rw [radial_chord]
    simp only [Int.one_mul,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.mul_assoc]
  have hR2:=Int.mul_le_mul_of_nonneg_right hR (by omega : 0≤R)
  rw [Int.one_mul] at hR2
  have hbase : 32*R+16*(R-1)*(R-1)≤R*(32*R) := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    rw [show R*(R*16)=16*(R*R) by ac_rfl,show R*(R*32)=32*(R*R) by ac_rfl]
    omega
  change hnum (cayley p) (cayley r)≤R*hden (cayley p) (cayley r)
  rw [disk_metric_num,disk_metric_den,Int.mul_assoc 2 (gap p),hgap,hchord]
  have h : 2*(16*R*D)+4*(4*(R-1)*(R-1)*D)=(32*R+16*(R-1)*(R-1))*D := by
    rw [Int.add_mul]
    simp only [←Int.mul_assoc,show (2:Int)*16=32 by decide,show (4:Int)*4=16 by decide]
  rw [h,←Int.mul_assoc]
  have h' : R*(2*(16*R*D))=R*(32*R)*D := by
    simp only [←Int.mul_assoc,show (2:Int)*16=32 by decide]
  rw [show R*(2*(16*R*D)*(cayleyD p*cayleyD r))=(R*(2*(16*R*D)))*cayleyD p*cayleyD r by ac_rfl,h']
  rw [Int.mul_assoc _ (cayleyD p),Int.mul_assoc _ (cayleyD p)]
  exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hbase hD)
    (Int.mul_nonneg (by have :=cayleyD_pos p; omega) (by have :=cayleyD_pos r; omega))

theorem close_scale_right_cancel {u v : Vec} {K c : Int} (hc : 0<c)
    (h : closeSq K u (Vec.scale (Z c) v)) : closeSq K u v := by
  unfold closeSq at *
  rw [dot_scale_right,dot_scale_left,dot_scale_right,sq_mul] at h
  have he : (Z (K*K)).mul ((dot u u).mul ((Z c).mul ((Z c).mul (dot v v))))=
      (sq (Z c)).mul ((Z (K*K)).mul ((dot u u).mul (dot v v))) := by
    unfold sq; simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he] at h
  exact le_cancel_left h (positive_mul (integer_pos c hc) (integer_pos c hc))

theorem annulus_origin_upper (u : CirclePoint) (R : Int) (hR : 1≤R)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (cayley (radial u R hR)) (cayley (radial u R hR))).natAbs:Int)≤n)
    (hr : 6*((spatial originChart originChart).natAbs:Int)≤n)
    (hpr : 6*((spatial (cayley (radial u R hR)) originChart).natAbs:Int)≤n) :
    closeSq (R+1) (fieldSample (cayley (radial u R hR)) n q) unitK := by
  let p:=cayley (radial u R hR)
  have h:=chart_origin_le u R hR
  have h' : 2*hnum p originChart≤R*(weight p*weight originChart) := by
    rw [weight_product]
    rw [←Int.mul_assoc,Int.mul_comm R 2,Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left h (by decide)
  have hh:=transfer_close_bound hn hd hs p originChart hp hr hpr hR h'
  rw [originChart_field] at hh
  exact close_scale_right_cancel (by omega : 0<32*n) hh

theorem annulus_origin_lower (u : CirclePoint) (R B : Int) (hB : 1≤B) (hRB : 64*B≤R)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (cayley (radial u R (by omega))) (cayley (radial u R (by omega)))).natAbs:Int)≤n)
    (hr : 6*((spatial originChart originChart).natAbs:Int)≤n)
    (hpr : 6*((spatial (cayley (radial u R (by omega))) originChart).natAbs:Int)≤n) :
    farSq B (fieldSample (cayley (radial u R (by omega))) n q) unitK := by
  let p:=cayley (radial u R (by omega))
  have hh:=radial_ratio_far u (firstQuadrant 0 1 (by decide)) R 1 (4*B) (by omega)
    (by decide) (by omega) (by omega)
  change (4*B)*hden p originChart<hnum p originChart at hh
  have hf : 4*B*(weight p*weight originChart)<2*hnum p originChart := by
    rw [weight_product,←Int.mul_assoc,Int.mul_comm (4*B) 2,Int.mul_assoc]
    omega
  have h:=transfer_far hn hd hs p originChart hp hr hpr hB hf
  rw [originChart_field] at h
  exact far_scale_right_cancel (by omega : 0<32*n) h

end HyperbolicBugma.AnnulusRadiusBounds
