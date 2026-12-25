import CutRouteBridge
import FrameUniqueness
import CompleteArmTailExclusion
import SweepBound

namespace HyperbolicBugma.ActualArmTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.AllCenters HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualChartRoutes HyperbolicBugma.SweepBound

theorem inv_unit_future (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true) :
    Future (inverseShift F unitK) := by
  refine ⟨?_,?_⟩
  · change (dot F.c0 unitK).positive=true
    rw [dot_unit_right]
    exact hF
  · rw [inverse_preserves_dot F hg]
    decide

theorem shift_future (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {v : Vec} (hv : Future v) : Future (shift F v) := by
  refine ⟨?_,?_⟩
  · rw [←dot_unit_right, dot_shift_inv F hg]
    exact future_product hv (inv_unit_future F hg hF)
  · rw [dot_shift F _ _ hg]
    exact hv.2

theorem center_inverse_future (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {v : Vec} (hv : Future v) : Future (inverseShift F v) := by
  have hc : dot F.c0 F.c0=Phi.one := (of_decide_eq_true hg).1
  refine ⟨?_,?_⟩
  · change (dot F.c0 v).positive=true
    exact future_product (center_future hc hF) hv
  · rw [inverse_preserves_dot F hg]
    exact hv.2

theorem shift_close (F : Frame) (hg : gramValid F=true) (u v : Vec) (K : Int) :
    closeSq K (shift F u) (shift F v) ↔ closeSq K u v := by
  unfold closeSq
  rw [dot_shift F u v hg,dot_shift F u u hg,dot_shift F v v hg]

theorem shift_far (F : Frame) (hg : gramValid F=true) (u v : Vec) (K : Int) :
    farSq K (shift F u) (shift F v) ↔ farSq K u v := by
  unfold farSq
  rw [dot_shift F u v hg,dot_shift F u u hg,dot_shift F v v hg]

theorem shift_edge (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {u v : Vec} (h : originalEdge u v) : originalEdge (shift F u) (shift F v) := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data h
  apply dot_originalEdge
  · rwa [dot_shift F _ _ hg]
  · exact (shift_future F hg hF (center_future hu hup)).1
  · rwa [dot_shift F _ _ hg]
  · exact (shift_future F hg hF (center_future hv hvp)).1
  · rwa [dot_shift F _ _ hg]

theorem inverse_edge (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {u v : Vec} (h : originalEdge u v) : originalEdge (inverseShift F u) (inverseShift F v) := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data h
  apply dot_originalEdge
  · rwa [inverse_preserves_dot F hg]
  · exact (center_inverse_future F hg hF (center_future hu hup)).1
  · rwa [inverse_preserves_dot F hg]
  · exact (center_inverse_future F hg hF (center_future hv hvp)).1
  · rwa [inverse_preserves_dot F hg]

theorem transport_route (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {u v : Vec} {xs : List Vec} (h : Route originalEdge u v xs) :
    Route originalEdge (shift F u) (shift F v) (xs.map (shift F)) :=
  route_map h (shift F) (fun _ _ _ _ he=>shift_edge F hg hF he)

theorem inverse_walk (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {u v : Vec} {n : Nat} (h : Walk u v n) : Walk (inverseShift F u) (inverseShift F v) n := by
  induction h with
  | nil hu=>exact Walk.nil (center_inverse_future F hg hF hu)
  | cons he r ih=>exact Walk.cons (inverse_edge F hg hF he) ih

/-- Geometry certified relative to the gadget origin remains certified
    when the actual lattice frame at a remote box is installed. -/
theorem no_walk_transport (F : Frame) (hg : gramValid F=true) (hF : F.c0.k.positive=true)
    {u v : Vec} {n : Nat} (h : ¬Walk u v n) : ¬Walk (shift F u) (shift F v) n := by
  intro hr
  have hi:=inverse_walk F hg hF hr
  rw [inverseShift_shift_general F _ hg,inverseShift_shift_general F _ hg] at hi
  exact h hi

/-- The exact coordinate coefficient magnitude is polynomial in
    the chosen anchor frame magnitude, independent of its address word. -/
theorem transported_size (F : Frame) {M C : Nat} (hF : fn F≤M) {v : Vec} (hv : vn v≤C) :
    vn (shift F v)≤2*M*C := by
  exact Nat.le_trans (shift_bound F v) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hF) hv)

end HyperbolicBugma.ActualArmTransport
