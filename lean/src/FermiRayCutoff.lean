import FermiRayRoutes
import FermiHorizontalEnds

namespace HyperbolicBugma.FermiRayCutoff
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


open HyperbolicBugma.FermiRayRoutes

theorem int_pow2_dominates (n : Nat) : (n:Int)<(2:Int)^(n+1) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [show n+1+1=(n+1)+1 by rfl,Int.pow_succ]
    have h0 : (1:Int)≤(2:Int)^(n+1) := by have hh:=HyperbolicBugma.DyadicAnnulus.pow2_pos (n+1); omega
    omega

theorem exists_power_gt (B : Int) : ∃ k : Nat,B<(2:Int)^k := by
  refine ⟨B.natAbs+1,?_⟩
  have h:=int_pow2_dominates B.natAbs
  omega

theorem ray_step_close (n : Nat) : closeSq 2 (eastCenter n) (eastCenter (n+1)) := by
  apply center_le_close (ray_actual n).2 (ray_actual _).2 (ray_actual n).1 (ray_actual _).1 (by decide)
  rw [ray_dot]
  exact Or.inr (by decide)

theorem ray_first_exit {A : Int} (hA : 1≤A) {n : Nat}
    (hn : ¬closeSq A unitK (eastCenter n)) :
    ∃ m,0<m ∧ m≤n ∧ ¬closeSq A unitK (eastCenter m) ∧ closeSq (4*A) unitK (eastCenter m) := by
  classical
  induction n with
  | zero=>
    have he : eastCenter 0=unitK:=rfl
    rw [he] at hn
    exact False.elim (hn (close_mono unitK_future unitK_future (by decide) hA (close_self _)))
  | succ n ih=>
    by_cases h : closeSq A unitK (eastCenter n)
    · have hclose:=close_triangle unitK_future (ray_actual n).2 (ray_actual _).2 h (ray_step_close n)
      refine ⟨n+1,by omega,by omega,hn,?_⟩
      simpa only [show (2:Int)*A*2=4*A by omega] using hclose
    · obtain ⟨m,hm,hmn,hfar,hnear⟩:=ih h
      exact ⟨m,hm,by omega,hfar,hnear⟩

theorem choose_ray_exit (A : Int) (hA : 1≤A) :
    ∃ n,0<n ∧ ¬closeSq A unitK (eastCenter n) ∧ closeSq (4*A) unitK (eastCenter n) := by
  obtain ⟨k,hk⟩:=exists_power_gt A
  have hf:=east_near_origin_far (show 0<A by omega) k hk
  obtain ⟨n,hn,_,hF,hC⟩:=ray_first_exit hA (not_close_far hf)
  exact ⟨n,hn,hF,hC⟩

end HyperbolicBugma.FermiRayCutoff
