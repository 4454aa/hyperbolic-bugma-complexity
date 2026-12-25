import FermiMacroLinks
import CutExtendedArms
import FermiHorizontalEnds

namespace HyperbolicBugma.FermiStrongGridScale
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


open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiRayCutoff
open HyperbolicBugma.FermiMirroredShoulder (chartMap mirror)
open HyperbolicBugma.FermiRightEndpoint (rightFrame)
open HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiUnitLine
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.CutExtendedArms HyperbolicBugma.OldPrefixRadiusBound

/-- Fixed constants, independent of the input graph.  Only row count
    depends on bounded bandwidth; horizontal translations do not
    change template size. -/
structure GridScale where
  T : Int
  R : Int
  hT : (2^120:Int)≤T
  hRT : R=512*T
  V : Nat
  vPos : 0<V
  vFar : ¬closeSq ((2^29)*R) unitK (eastCenter V)
  vNear : closeSq (4*((2^29)*R)) unitK (eastCenter V)
  k : Nat
  kBig : 2*(4*((2^64)*R)*((2^64)*R)*(4^9))<(2:Int)^k
  kTrim : 2*(2*(2*((2^39)*R)*3)*(2*((2^39)*R)*3))<(2:Int)^k
  kOpp : 2*((2*(6144*((2^39)*R))*(4^9))*(2*(6144*((2^39)*R))*(4^9))+1)<(2:Int)^k
  -- spacing in vertical coordinate, not a geometric length parameter
  base : Nat
  baseBig : 2*k≤base
  basePos : 0<base
  step : Nat
  stepBig : 2*k≤step
  stepV : 2*V+1≤step

theorem exists_grid_scale : ∃ S : GridScale, HyperbolicBugma.AnnulusStageList.lowR HyperbolicBugma.DyadicAnnulus.stages=S.R := by
  obtain ⟨T,hT,hR⟩:=cutoff_radius_div_sharp
  let R:=512*T
  have hRT:R=512*T:=rfl
  have hRpos : 0<R := by dsimp [R]; omega
  let A:=(2^29:Int)*R
  let C:=(2^39:Int)*R
  let U:=6144*C
  let P:=(2^64:Int)*R
  let G:=2*U*(4^9)
  let D:=G*G+1
  obtain ⟨V,hVp,hVf,hVn⟩:=choose_ray_exit A (by dsimp [A]; omega)
  have hCpos:0<C:=by dsimp [C]; omega
  have hPpos:0<P:=by dsimp [P]; omega
  have hUpos:0<U:=by dsimp [U]; omega
  have hGpos:0<G:=by dsimp [G]; omega
  have hDpos:0<D:=by dsimp [D]; have h:=Int.mul_nonneg (by omega : 0≤G) (by omega : 0≤G); omega
  let N:=2*(4*P*P*(4^9))+2*(2*(2*C*3)*(2*C*3))+2*D
  obtain ⟨k,hk⟩:=exists_power_gt N
  have hN1 : 0≤2*(4*P*P*(4^9)) := Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by decide))
  have hN2 : 0≤2*(2*(2*C*3)*(2*C*3)) := Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
  have hN3 : 0≤2*D := by omega
  refine ⟨⟨T,R,hT,hRT,V,hVp,hVf,hVn,k,?_,?_,?_,2*k+1,by omega,by omega,2*k+2*V+1,by omega,by omega⟩,hR⟩
  · change 2*(4*P*P*(4^9))<(2:Int)^k
    dsimp [N] at hk
    omega
  · change 2*(2*(2*C*3)*(2*C*3))<(2:Int)^k
    dsimp [N] at hk
    omega
  · change 2*D<(2:Int)^k
    dsimp [N] at hk
    omega

def GridScale.row (S : GridScale) (j : Nat) := S.base+j*S.step

theorem GridScale.row_big (S : GridScale) (j : Nat) : 2*S.k≤S.row j := by
  unfold GridScale.row; have :=S.baseBig; omega

theorem GridScale.row_pos (S : GridScale) (j : Nat) : 0<S.row j := by
  unfold GridScale.row; have :=S.basePos; omega

theorem GridScale.row_gap (S : GridScale) {j k : Nat} (h : j<k) : S.row j+2*S.k≤S.row k := by
  unfold GridScale.row
  have h1:=Nat.mul_le_mul_right S.step (show j+1≤k by omega)
  rw [Nat.add_mul,Nat.one_mul] at h1
  have :=S.stepBig
  omega

theorem GridScale.row_succ (S : GridScale) (j : Nat) : S.row (j+1)=S.row j+S.step := by
  unfold GridScale.row; rw [Nat.add_mul,Nat.one_mul]; omega

end HyperbolicBugma.FermiStrongGridScale
