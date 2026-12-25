import FermiLocalExtensionExact
import OldPrefixRadiusBound

namespace HyperbolicBugma.FermiIndexedExtension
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

open HyperbolicBugma.FermiLocalExtension
open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FermiRayRoutes
open HyperbolicBugma.CardinalRayGap
open HyperbolicBugma.OldPrefixRadiusBound

theorem local_ray_continue_indexed {s : Fin 4} {i j : Nat} {T U A R : Int}
    (hT : 0<T) (hU : 0<U) (hR : 0<R) (hRA : R≤A)
    (hOldFar : ¬closeSq T unitK (shift (cardFrame s) (eastCenter i)))
    (hOldNear : closeSq R unitK (shift (cardFrame s) (eastCenter i)))
    (hNewFar : ¬closeSq A unitK (shift (cardFrame s) (eastCenter j)))
    (hNewNear : closeSq U unitK (shift (cardFrame s) (eastCenter j))) :
    ∃ zs,Route originalEdge (shift (cardFrame s) (eastCenter i)) (shift (cardFrame s) (eastCenter j)) zs ∧
      ∀ z∈zs,dot z z=Phi.one ∧ Future z ∧ closeSq U unitK z ∧
      (¬closeSq T unitK z) ∧ (∃ n,i≤n ∧ n≤j ∧ z=shift (cardFrame s) (eastCenter n)) := by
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
  have hnJ : n≤j:=by omega
  refine ⟨?_,shift_future F hF.1 hF.2.2 vf,?_,?_,⟨n,hn,hnJ,rfl⟩⟩
  · rwa [dot_shift F _ _ hF.1]
  · apply (he _ _).mpr
    apply center_le_close unitK_future vf (by decide) vn (by omega)
    rw [ray_dot_origin]
    exact le_trans (axis_c_mono hnJ) (ray_radius_upper hU hjNear)
  · intro hc
    exact radius_order_mono hT hn hiFar ((he _ _).mp hc)

/-- Near/far split, independent of the outer endpoint. Near the
    original annulus use its huge angular separation; farther away use
    radial distance. Thus no matter how long the outward continuation,
    it clears all foreign old annular arms by the same constant. -/
theorem indexed_extension_foreign {s : Fin 4} {i n : Nat} {T R : Int} {v : Vec}
    (hT : (2^120:Int)≤T) (hRT : R=512*T) (hin : i≤n)
    (hOldFar : ¬closeSq T unitK (shift (cardFrame s) (eastCenter i)))
    (hv : Future v) (hVNear : closeSq (768*R) unitK v)
    (hGap : ¬closeSq (2^60) (shift (cardFrame s) (eastCenter i)) v) :
    ¬closeSq (4^9) (shift (cardFrame s) (eastCenter n)) v := by
  let F:=cardFrame s
  have hF:=card_frame_valid s
  let z:=shift F (eastCenter n)
  let a:=shift F (eastCenter i)
  let P:=(2^29:Int)*R
  have hRpos : 0<R:=by omega
  have hPpos : 0<P:=by dsimp [P]; omega
  have ha:=shift_future F hF.1 hF.2.2 (ray_actual i).2
  have hz:=shift_future F hF.1 hF.2.2 (ray_actual n).2
  have he : ∀ K : Int,∀ m : Nat,closeSq K unitK (shift F (eastCenter m))↔closeSq K unitK (eastCenter m) := by
    intro K m
    have h:=shift_close F hF.1 unitK (eastCenter m) K
    rwa [card_origin s] at h
  classical
  by_cases hNear : closeSq P unitK z
  · have hTM : P≤T*(2^38) := by dsimp [P]; omega
    have hOF : ¬closeSq T unitK (eastCenter i):=fun h=>hOldFar ((he _ _).mpr h)
    have hNN : closeSq P unitK (eastCenter n):=(he _ _).mp hNear
    have h1:=ray_segment_close (i:=i) (j:=n) (r:=n) (T:=T) (U:=P) (M:=2^38)
      (by omega) hPpos (by decide) hTM hOF hNN hin (by omega)
    have h2 : closeSq (2^38) a z := (shift_close F hF.1 _ _ _).mpr h1
    exact extension_away_from_foreign_arm ha hz hv (by decide) (by decide) (by decide) h2 hGap
  · intro hc
    have hh:=close_triangle unitK_future hv hz hVNear (close_symm hc)
    have hComp : 2*(768*R)*(4^9)≤P := by dsimp [P]; omega
    exact hNear (close_mono unitK_future hz (by omega) hComp hh)

end HyperbolicBugma.FermiIndexedExtension
