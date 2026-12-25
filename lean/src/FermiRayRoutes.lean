import FermiRayContinuation
import CutArmRadiusBundle

namespace HyperbolicBugma.FermiRayRoutes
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

theorem east_ray_edge (i : Nat) : originalEdge (eastCenter i) (eastCenter (i+1)) := by
  obtain ⟨hn,hf⟩:=ray_actual i
  obtain ⟨hn',hf'⟩:=ray_actual (i+1)
  apply dot_originalEdge hn hf.1 hn' hf'.1
  rw [ray_dot]
  decide

theorem east_ray_route (i n : Nat) :
    Route originalEdge (eastCenter i) (eastCenter (i+n)) (steps eastCenter n i) :=
  steps_route eastCenter n i (fun t _ _ => east_ray_edge t)

theorem east_ray_interval {i j : Nat} (hij : i≤j) :
    Route originalEdge (eastCenter i) (eastCenter j) (steps eastCenter (j-i) i) := by
  have h:=east_ray_route i (j-i)
  rw [show i+(j-i)=j by omega] at h
  exact h

theorem all_ray_centers_close {i j : Nat} {T U M : Int}
    (hij : i≤j) (hT : 0<T) (hU : 0<U) (hM : 0≤M) (hTM : U≤T*M)
    (hi : ¬closeSq T unitK (eastCenter i)) (hj : closeSq U unitK (eastCenter j)) :
    ∀ v∈steps eastCenter (j-i) i,Future v ∧ dot v v=Phi.one ∧ closeSq M (eastCenter i) v := by
  intro v hv
  obtain ⟨r,hr,hr',rfl⟩:=steps_member eastCenter (j-i) i hv
  exact ⟨(ray_actual r).2,(ray_actual r).1,ray_segment_close hT hU hM hTM hi hj hr (by omega)⟩

end HyperbolicBugma.FermiRayRoutes
