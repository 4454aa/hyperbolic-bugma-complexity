import FermiLocalExtension
import CardinalRayGap

namespace HyperbolicBugma.FermiLocalExtensionExact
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
theorem local_ray_continue_exact {s : Fin 4} {i j : Nat} {T U M A R : Int}
    (hT : 0<T) (hU : 0<U) (hM : 0≤M) (hR : 0<R) (hRA : R≤A) (hTM : U≤T*M)
    (hOldFar : ¬closeSq T unitK (shift (cardFrame s) (eastCenter i)))
    (hOldNear : closeSq R unitK (shift (cardFrame s) (eastCenter i)))
    (hNewFar : ¬closeSq A unitK (shift (cardFrame s) (eastCenter j)))
    (hNewNear : closeSq U unitK (shift (cardFrame s) (eastCenter j))) :
    ∃ zs,Route originalEdge (shift (cardFrame s) (eastCenter i)) (shift (cardFrame s) (eastCenter j)) zs ∧
      ∀ z∈zs,dot z z=Phi.one ∧ Future z ∧ closeSq M (shift (cardFrame s) (eastCenter i)) z ∧
      (¬closeSq T unitK z) ∧ (∃ n,z=shift (cardFrame s) (eastCenter n)) := by
  let F:=cardFrame s
  have hF:=card_frame_valid s
  have he : ∀ K : Int,∀ n : Nat,closeSq K unitK (shift F (eastCenter n))↔closeSq K unitK (eastCenter n) := by
    intro K n
    have h:=shift_close F hF.1 unitK (eastCenter n) K
    rwa [card_origin s] at h
  have hiFar : ¬closeSq T unitK (eastCenter i):=fun h=>hOldFar ((he _ _).mpr h)
  have hiNear : closeSq R unitK (eastCenter i):=(he _ _).mp hOldNear
  have hjFar : ¬closeSq R unitK (eastCenter j) := fun h=>hNewFar ((he _ _).mpr
    (close_mono unitK_future (ray_actual j).2 (by omega) hRA h))
  have hjNear : closeSq U unitK (eastCenter j):=(he _ _).mp hNewNear
  have hij := ray_index_order hR hiNear hjFar
  let ys:=steps eastCenter (j-i) i
  refine ⟨ys.map (shift F),transport_route F hF.1 hF.2.2 (east_ray_interval (by omega)),?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
  obtain ⟨n,hn,hn',rfl⟩:=steps_member eastCenter (j-i) i hv
  obtain ⟨vn,vf⟩:=ray_actual n
  have hclose:=ray_segment_close hT hU hM hTM hiFar hjNear hn (by omega)
  refine ⟨?_,shift_future F hF.1 hF.2.2 vf,(shift_close F hF.1 (eastCenter i) (eastCenter n) M).mpr hclose,?_,⟨n,rfl⟩⟩
  · rwa [dot_shift F _ _ hF.1]
  · intro hc
    exact radius_order_mono hT hn hiFar ((he _ _).mp hc)


end HyperbolicBugma.FermiLocalExtensionExact
