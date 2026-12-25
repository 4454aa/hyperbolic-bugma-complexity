import AnnulusRadiusBounds
namespace HyperbolicBugma.AnnulusRadiusSharp
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.SampleTransfer HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RationalDisk
open HyperbolicBugma.RadialMetric HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest
open HyperbolicBugma.OriginGuard HyperbolicBugma.SampleRadiusBound
set_option maxHeartbeats 1000000


theorem chart_origin_far_sharp (u : CirclePoint) (R B : Int) (hR : 1≤R) (hB : 1≤B)
    (hRB : 8*B≤R) :
    (4*B)*hden (cayley (radial u R hR)) originChart<hnum (cayley (radial u R hR)) originChart := by
  let v:=firstQuadrant 0 1 (by decide)
  let p:=radial u R hR
  let r:=radial v 1 (by decide)
  let D:=u.d*v.d*(u.d*v.d)
  have hD : 0<D:=Int.mul_pos (Int.mul_pos u.dpos v.dpos) (Int.mul_pos u.dpos v.dpos)
  have hgap : gap p*gap r=16*R*D := by
    unfold p r D
    rw [radial_gap_product,Int.mul_one]
  have hchord : chord p r=4*(R-1)*(R-1)*D := by
    unfold p r D
    rw [radial_chord]
    simp only [Int.one_mul,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.mul_assoc]
  have hR2:=Int.mul_le_mul_of_nonneg_right hRB (by omega : 0≤R)
  have hbase : (4*B)*(32*R)<32*R+16*(R-1)*(R-1) := by
    -- Normalize products without evaluating any unbounded radius.
    have he : (4*B)*(32*R)=16*((8*B)*R) := by
      rw [show (32:Int)=4*8 by decide,show (16:Int)=4*4 by decide]; ac_rfl
    have he' : 32*R+16*(R-1)*(R-1)=16*(R*R+1) := by
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      simp only [show R*(R*16)=16*(R*R) by ac_rfl]
      omega
    rw [he,he']
    exact Int.mul_lt_mul_of_pos_left (by omega) (by decide)
  change (4*B)*hden (cayley p) (cayley r)<hnum (cayley p) (cayley r)
  rw [disk_metric_num,disk_metric_den,Int.mul_assoc 2 (gap p),hgap,hchord]
  have he : 2*(16*R*D)+4*(4*(R-1)*(R-1)*D)=(32*R+16*(R-1)*(R-1))*D := by
    rw [Int.add_mul]
    simp only [←Int.mul_assoc,show (2:Int)*16=32 by decide,show (4:Int)*4=16 by decide]
  rw [he,show (4*B)*(2*(16*R*D)*(cayleyD p*cayleyD r))=
      ((4*B)*(32*R))*D*(cayleyD p*cayleyD r) by rw [show (32:Int)=2*16 by decide]; ac_rfl]
  exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right hbase hD) (Int.mul_pos (cayleyD_pos p) (cayleyD_pos r))

theorem annulus_origin_lower_sharp (u : CirclePoint) (R B : Int) (hB : 1≤B) (hRB : 8*B≤R)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (cayley (radial u R (by omega))) (cayley (radial u R (by omega)))).natAbs:Int)≤n)
    (hr : 6*((spatial originChart originChart).natAbs:Int)≤n)
    (hpr : 6*((spatial (cayley (radial u R (by omega))) originChart).natAbs:Int)≤n) :
    farSq B (fieldSample (cayley (radial u R (by omega))) n q) unitK := by
  let p:=cayley (radial u R (by omega))
  have hh:=chart_origin_far_sharp u R B (by omega) hB hRB
  change (4*B)*hden p originChart<hnum p originChart at hh
  have hf : 4*B*(weight p*weight originChart)<2*hnum p originChart := by
    rw [weight_product,←Int.mul_assoc,Int.mul_comm (4*B) 2,Int.mul_assoc]
    omega
  have h:=transfer_far hn hd hs p originChart hp hr hpr hB hf
  rw [originChart_field] at h
  exact far_scale_right_cancel (by omega : 0<32*n) h

end HyperbolicBugma.AnnulusRadiusSharp
