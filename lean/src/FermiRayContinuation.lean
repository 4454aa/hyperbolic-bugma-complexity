import FermiRayBounds

namespace HyperbolicBugma.FermiRayContinuation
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

theorem ray_actual (i : Nat) : dot (eastCenter i) (eastCenter i)=Phi.one ∧ Future (eastCenter i) := by
  rw [ray_anchor]
  exact anchor_actual i 0

theorem ray_radius_lower {T : Int} (hT : 0<T) {i : Nat}
    (h : ¬closeSq T unitK (eastCenter i)) : Le (Z T) (axis i).c := by
  rcases positive_trichotomy ((axis i).c.sub (Z T)) with he|hp|hn
  · exact Or.inl he
  · exact Or.inr hp
  · exfalso
    rw [neg_sub_swap] at hn
    apply h
    apply center_le_close unitK_future (ray_actual i).2 (by decide) (ray_actual i).1 (by omega)
    rw [ray_dot_origin]
    exact Or.inr hn

theorem ray_radius_upper {U : Int} (hU : 0<U) {i : Nat}
    (h : closeSq U unitK (eastCenter i)) : Le (axis i).c (Z U) := by
  rw [←ray_dot_origin]
  exact close_center_le unitK_future (ray_actual i).2 (by decide) (ray_actual i).1 hU h

theorem ray_close_of_radius {M : Int} (hM : 0≤M) {a b : Nat}
    (h : Le (axis b).c (Z M)) : closeSq M (eastCenter a) (eastCenter (a+b)) := by
  apply center_le_close (ray_actual a).2 (ray_actual _).2 (ray_actual a).1 (ray_actual _).1 hM
  rwa [ray_dot]

theorem ray_index_order {i j : Nat} {M : Int} (hM : 0<M)
    (hi : closeSq M unitK (eastCenter i)) (hj : ¬closeSq M unitK (eastCenter j)) : i<j := by
  by_cases h : i<j
  · exact h
  exfalso
  have hjle : j≤i:=by omega
  apply hj
  apply center_le_close unitK_future (ray_actual j).2 (by decide) (ray_actual j).1 (by omega)
  rw [ray_dot_origin]
  exact le_trans (axis_c_mono hjle) (ray_radius_upper hM hi)

/-- If the outer ray endpoint is only a fixed radial factor farther
    from the anchor, every intermediate original ray center is within
    that same metric factor of the inner endpoint. -/
theorem ray_segment_close {i j r : Nat} {T U M : Int}
    (hT : 0<T) (hU : 0<U) (hM : 0≤M) (hTM : U≤T*M)
    (hi : ¬closeSq T unitK (eastCenter i)) (hj : closeSq U unitK (eastCenter j))
    (hir : i≤r) (hrj : r≤j) :
    closeSq M (eastCenter i) (eastCenter r) := by
  let b:=r-i
  have hr : r=i+b:=by dsimp [b]; omega
  have h1 := le_mul_right (ray_radius_lower hT hi) (Or.inr (axis b).cpos)
  have h2 := le_trans h1 (axis_mul_lower i b)
  have h3 : Le (axis (i+b)).c (Z U) := by rw [←hr]; exact le_trans (axis_c_mono hrj) (ray_radius_upper hU hj)
  have h4:=le_trans (le_trans h2 h3) (le_z hTM)
  rw [←z_mul] at h4
  have h5:=le_cancel_left h4 (integer_pos T hT)
  have hh:=ray_close_of_radius (a:=i) hM h5
  rwa [←hr] at hh

end HyperbolicBugma.FermiRayContinuation
