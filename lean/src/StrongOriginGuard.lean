import OriginGuard
import AnnulusRadiusSharp

namespace HyperbolicBugma.StrongOriginGuard
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.SampleTransfer HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RationalDisk
open HyperbolicBugma.RadialMetric HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest


open HyperbolicBugma.OriginGuard
def guardChecked69 (v : Vec) : Bool :=
  decide (dot v v=Phi.one) && v.k.positive && !((v.k.sub ⟨2^69,0⟩).positive)
theorem lock_guard_radius69 :
    (HyperbolicBugma.TailData.lockGadget.core ++ HyperbolicBugma.TailData.lockGadget.walls).all guardChecked69=true := by native_decide
theorem cross_guard_radius69 :
    (HyperbolicBugma.TailData.crossGadget.core ++ HyperbolicBugma.TailData.crossGadget.walls).all guardChecked69=true := by native_decide

theorem guard_checked69_close {v : Vec} (h : guardChecked69 v=true) :
    Future v ∧ closeSq (2^69) unitK v := by
  simp only [guardChecked69,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,hp⟩,hfar⟩ := h
  have hF := center_future hn hp
  refine ⟨hF,center_le_close unitK_future hF (by decide) hn (by decide) ?_⟩
  unfold Le
  rw [TailSeparation.dot_swap,dot_unit_right]
  have hf : (v.k.sub (Z (2^69))).positive=false := by
    change (!(v.k.sub (Z (2^69))).positive)=true at hfar
    cases he:(v.k.sub (Z (2^69))).positive <;> simp_all
  exact nn_sub_from_not_greater hf


theorem annulus_guard_far {p u v : Vec} (hp : Future p) (hu : Future u)
    (hup : closeSq 192 u p) (hfar : farSq (2^97) p unitK)
    (hv : guardChecked69 v=true) : ¬closeSq (4^9) v u := by
  intro h
  obtain ⟨hvF,hvc⟩:=guard_checked69_close hv
  have h1:=close_triangle unitK_future hvF hu hvc h
  have h2:=close_triangle unitK_future hu hp h1 hup
  have h3:=close_mono unitK_future hp (by decide : (0:Int)≤2*(2*(2^69)*(4^9))*192)
    (by decide : (2*(2*(2^69)*(4^9))*192:Int)≤2^97) h2
  exact not_close_far (far_symm hfar) h3

end HyperbolicBugma.StrongOriginGuard
