import RadialMetric
import SampleTransfer
import ComputedEdges
import TailGlue

namespace HyperbolicBugma.OriginGuard
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.SampleTransfer HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RationalDisk
open HyperbolicBugma.RadialMetric HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest

def originChart : RationalPoint := cayley (radial (firstQuadrant 0 1 (by decide)) 1 (by decide))

theorem originChart_field (n q : Int) :
    fieldSample originChart n q=Vec.scale (Z (32*n)) unitK := by
  apply vec_ext <;> apply phi_ext <;> simp [originChart,cayley,radial,firstQuadrant,gap,cayleyD,fieldSample,time,h1,h2,Vec.scale,Z,unitK,Phi.mul,Phi.one,Phi.zero,Int.mul_comm]

theorem far_scale_right_cancel {u v : Vec} {K c : Int} (hc : 0<c)
    (h : farSq K u (Vec.scale (Z c) v)) : farSq K u v := by
  unfold farSq at *
  rw [dot_scale_right,dot_scale_left,dot_scale_right,sq_mul] at h
  have he : (Z (K*K)).mul ((dot u u).mul ((Z c).mul ((Z c).mul (dot v v))))=
      (sq (Z c)).mul ((Z (K*K)).mul ((dot u u).mul (dot v v))) := by
    unfold sq; simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he] at h
  exact lt_cancel_left h (positive_mul (integer_pos c hc) (integer_pos c hc))

/-- At the chosen cutoff radius every annulus point has a huge exact
    metric gap to the gadget origin, preserved under rational sampling. -/
theorem annulus_origin_far (u : CirclePoint) (R : Int) (hR : (2^100:Int)≤R)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (cayley (radial u R (by omega))) (cayley (radial u R (by omega)))).natAbs:Int)≤n)
    (hr : 6*((spatial originChart originChart).natAbs:Int)≤n)
    (hpr : 6*((spatial (cayley (radial u R (by omega))) originChart).natAbs:Int)≤n) :
    farSq (2^90) (fieldSample (cayley (radial u R (by omega))) n q) unitK := by
  let p:=cayley (radial u R (by omega))
  have hh:=radial_ratio_far u (firstQuadrant 0 1 (by decide)) R 1 (2^92) (by omega)
    (by decide) (by decide) (by omega)
  change (2^92)*hden p originChart<hnum p originChart at hh
  have hf : 4*(2^90)*(weight p*weight originChart)<2*hnum p originChart := by
    rw [weight_product,show (4*(2^90):Int)=2^92 by decide,←Int.mul_assoc,Int.mul_comm (2^92:Int) 2,Int.mul_assoc]
    omega
  have h:=transfer_far hn hd hs p originChart hp hr hpr (by decide) hf
  rw [originChart_field] at h
  exact far_scale_right_cancel (by omega : 0<32*n) h

theorem far_symm {u v : Vec} {K : Int} (h : farSq K u v) : farSq K v u := by
  unfold farSq at *
  rw [TailSeparation.dot_swap v u,pmul_comm (dot v v) (dot u u)]
  exact h

def guardChecked (v : Vec) : Bool :=
  decide (dot v v=Phi.one) && v.k.positive && !((v.k.sub ⟨2^70,0⟩).positive)
theorem lock_guard_radius :
    (HyperbolicBugma.TailData.lockGadget.core ++ HyperbolicBugma.TailData.lockGadget.walls).all guardChecked=true := by native_decide
theorem cross_guard_radius :
    (HyperbolicBugma.TailData.crossGadget.core ++ HyperbolicBugma.TailData.crossGadget.walls).all guardChecked=true := by native_decide

theorem guard_checked_close {v : Vec} (h : guardChecked v=true) :
    Future v ∧ closeSq (2^70) unitK v := by
  simp only [guardChecked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,hp⟩,hfar⟩ := h
  have hF := center_future hn hp
  refine ⟨hF,center_le_close unitK_future hF (by decide) hn (by decide) ?_⟩
  unfold Le
  rw [TailSeparation.dot_swap,dot_unit_right]
  have hf : (v.k.sub (Z (2^70))).positive=false := by
    change (!(v.k.sub (Z (2^70))).positive)=true at hfar
    cases he:(v.k.sub (Z (2^70))).positive <;> simp_all
  exact nn_sub_from_not_greater hf

/-- No opened radius-two room around an annular sample route can reach
    any of the explicitly certified core or wall cells. The same guard
    certificate applies to both locked and crossing gadgets. -/
theorem annulus_no_guard_room {p u v : Vec} (hp : Future p) (hup : closeSq 192 u p)
    (hfar : farSq (2^90) p unitK) (hv : guardChecked v=true)
    {k : Nat} (hk : k≤2) : ¬Walk v u k := by
  intro h
  obtain ⟨hvF,huF,hvu⟩ := walk_close h
  have hk0 : (0:Int)≤4^k := by
    have hh : ∀ i : Fin 3, (0:Int)≤4^i.val := by decide
    exact hh ⟨k,by omega⟩
  have hk' : (4:Int)^k≤16 := by
    have hh : ∀ i : Fin 3, (4:Int)^i.val≤16 := by decide
    exact hh ⟨k,by omega⟩
  have h16 := close_mono hvF huF hk0 hk' hvu
  have h0:= (guard_checked_close hv).2
  have h1:=close_triangle unitK_future hvF huF h0 h16
  have h2:=close_triangle unitK_future huF hp h1 hup
  have h3:=close_mono unitK_future hp (by decide : (0:Int)≤2*(2*(2^70)*16)*192)
    (by decide : (2*(2*(2^70)*16)*192:Int)≤2^90) h2
  exact not_close_far (far_symm hfar) h3

end HyperbolicBugma.OriginGuard
