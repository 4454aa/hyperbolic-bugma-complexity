import FermiHalfspace
import FermiMacroLinks

namespace HyperbolicBugma.FermiHalfspaceRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumnLine
open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)


open HyperbolicBugma.FermiGridSources (line_c_monoN)
open HyperbolicBugma.FermiStripClearance (line_axis_distance)
open HyperbolicBugma.FermiAxisNearest


open HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiVerticalRoute


open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiEdges HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiShoulderShell
open HyperbolicBugma.ActualArmTransport (transport_route shift_close shift_future)
open HyperbolicBugma.OriginGuard (far_symm)
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiLocalExtension

open HyperbolicBugma.CardinalRayGap HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames
open HyperbolicBugma.FrameUniqueness (rotationFrame)
open HyperbolicBugma.ActualRouteFrames (frameValid)



open HyperbolicBugma.FermiHalfspace
open HyperbolicBugma.SweepBound (inverseShift_shift_general)
open HyperbolicBugma.GramInverse (inverseShift_right)
open HyperbolicBugma.FermiRayRoutes
open HyperbolicBugma.FermiRayContinuation
open HyperbolicBugma.FermiMirroredShoulder
open HyperbolicBugma.ActualArmTransport (inverse_edge)
open HyperbolicBugma.CutArmRay (endpoint_mem)
open HyperbolicBugma.FermiAllCardinals

theorem opposite_halfspace_no_close {u v : Vec} {L : Int} (hL : 0≤L)
    (hu : Future u) (hv : Future v) (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hside : NN u.x) (hopp : NN (pneg v.x))
    (hclear : ∀ z,Future z→z.x=Phi.zero→¬closeSq L u z) : ¬closeSq L u v := by
  intro he
  have hgap:=clear_axis_proj_large hL hu hun hclear
  have h1:=le_mul_left (proj_norm_ge hvn) (Or.inr (proj_future hu).2)
  rw [pmul_one] at h1
  have h2:=le_trans h1 (projected_dot_sq_lower u v)
  have h3:=le_sq (cross_side_dot_lower hside hopp) (Or.inr (future_product (proj_future hu) (proj_future hv))) (Or.inr (future_product hu hv))
  have h4:=lt_trans_le hgap (le_trans h2 h3)
  unfold closeSq at he
  rw [hun,hvn,pmul_one,pmul_one] at he
  have hbad:=lt_trans_le h4 he
  unfold Lt at hbad
  rw [show (Z (L*L)).sub (Z (L*L))=Phi.zero by apply phi_ext <;> simp [Phi.sub,Phi.zero]] at hbad
  contradiction

theorem route_head_mem {A : Type} {E : A→A→Prop} {a b : A} {xs : List A}
    (h : Route E a b xs) : a∈xs := by cases h <;> simp

theorem route_positive_x {a b : Vec} {xs : List Vec} {L : Int} (hL : 2≤L)
    (hroute : Route originalEdge a b xs) (ha : a.x.positive=true)
    (hProps : ∀ u∈xs,Future u ∧ dot u u=Phi.one ∧ ∀ z,Future z→z.x=Phi.zero→¬closeSq L u z) :
    ∀ u∈xs,u.x.positive=true := by
  induction hroute with
  | single a=>
    intro u hu
    have h : u=a:=by simpa using hu
    simpa only [h] using ha
  | @cons a c b xs he hr ih=>
    obtain ⟨haF,haN,haC⟩:=hProps a (List.mem_cons_self ..)
    have hcMem := route_head_mem hr
    obtain ⟨hcF,hcN,hcC⟩:=hProps c (List.mem_cons_of_mem _ hcMem)
    have hclose : closeSq 2 a c := by
      apply center_le_close haF hcF haN hcN (by decide)
      have hd:=(originalEdge_data he).2.2.2.2
      rw [hd]
      exact Or.inr (by decide)
    have hc:=axis_side_retained hL haF hcF haN hcN (Or.inr ha) hclose haC
    intro u hu
    rcases List.mem_cons.mp hu with h|h
    · rwa [h]
    · exact ih hc (fun u hu=>hProps u (List.mem_cons_of_mem _ hu)) u h

theorem chart_inv_edge' (F : Frame) (hF : frameValid F) (rev : Bool) {u v : Vec} (he : originalEdge u v) :
    originalEdge (chartInv F rev u) (chartInv F rev v) :=
  mirror_edge rev (inverse_edge F hF.1 hF.2.2 he)

theorem chart_inv_map_same (F : Frame) (hF : frameValid F) (rev : Bool) (u : Vec) :
    chartInv F rev (chartMap F rev u)=u := by
  unfold chartInv chartMap
  rw [inverseShift_shift_general F _ hF.1,mirror_twice]

theorem chart_map_inv_same (F : Frame) (hF : frameValid F) (rev : Bool) (u : Vec) :
    chartMap F rev (chartInv F rev u)=u := by
  unfold chartInv chartMap
  rw [mirror_twice,inverseShift_right F _ hF.1]

/-- Complete actual route in one side of an incident vertical axis,
    assuming the quantitative axis clearance already proved. -/
theorem mapped_route_halfspace (F : Frame) (hF : frameValid F) (rev : Bool)
    {a b : Vec} {xs : List Vec} {L : Int} (hL : 2≤L)
    (hroute : Route originalEdge a b xs) (ha : (chartInv F rev a).x.positive=true)
    (hProps : ∀ u∈xs,Future u ∧ dot u u=Phi.one ∧
      ∀ z,Future z→(inverseShift F z).x=Phi.zero→¬closeSq L u z) :
    ∀ u∈xs,(chartInv F rev u).x.positive=true := by
  have hr := route_map hroute (chartInv F rev) (fun _ _ _ _ he=>chart_inv_edge' F hF rev he)
  have hAll : ∀ w∈xs.map (chartInv F rev),Future w ∧ dot w w=Phi.one ∧ ∀ z,Future z→z.x=Phi.zero→¬closeSq L w z := by
    intro w hw
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hw
    obtain ⟨huF,huN,hclear⟩:=hProps u hu
    refine ⟨chart_inv_future F hF rev huF,by rwa [chart_inv_dot F hF],?_⟩
    intro z hz hzx hclose
    let v:=chartMap F rev z
    have hvF:=chart_map_future F hF rev hz
    have he : (inverseShift F v).x=Phi.zero := by
      unfold v chartMap
      rw [inverseShift_shift_general F _ hF.1]
      exact mirror_x_axis rev hzx
    have h' : chartInv F rev v=z := chart_inv_map_same F hF rev _
    rw [←h'] at hclose
    exact hclear v hvF he ((chart_inv_close F hF rev).mp hclose)
  have h:=route_positive_x hL hr ha hAll
  intro u hu
  exact h _ (List.mem_map.mpr ⟨u,hu,rfl⟩)

end HyperbolicBugma.FermiHalfspaceRoute
