import FermiUnitLine

namespace HyperbolicBugma.FermiFarColumnLine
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


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi)

theorem line_unit_to_far_axis {i q k : Nat} {t : LinePoint} (ht : UnitLine t)
    {K : Int} (hk : K<(2:Int)^k) (hd : i+2*k+1≤q) :
    Lt ((Z K).mul ((advanceN i t).d.mul (axis q).d))
      (lineDot (advanceN i t) (axis q)) := by
  let n:=q-i-1
  have hq : q=i+(n+1):=by dsimp [n]; omega
  have he : axis q=advanceN i (advanceN (n+1) axisOrigin) := by rw [hq,axis,advanceN_add]
  rw [he,dot_advanceN,advanceN_d,advanceN_d,advanceN_d]
  exact line_interval_far_long k n (by dsimp [n]; omega) t axisOrigin ht.2 unit_axis0.1 hk

#check line_unit_to_far_axis
theorem line_far_axis_to_unit {i q k : Nat} {t : LinePoint} (ht : UnitLine t)
    {K : Int} (hk : K<(2:Int)^k) (hd : q+2*k+1≤i) :
    Lt ((Z K).mul ((axis q).d.mul (advanceN i t).d))
      (lineDot (axis q) (advanceN i t)) := by
  let n:=i-q-1
  have hi : i=q+(n+1):=by dsimp [n]; omega
  have he : advanceN i t=advanceN q (advanceN (n+1) t) := by rw [hi,advanceN_add]
  rw [he,axis,dot_advanceN,advanceN_d,advanceN_d,advanceN_d]
  exact line_interval_far_long k n (by dsimp [n]; omega) axisOrigin t unit_axis0.2 ht.1 hk

#check line_far_axis_to_unit
end HyperbolicBugma.FermiFarColumnLine
