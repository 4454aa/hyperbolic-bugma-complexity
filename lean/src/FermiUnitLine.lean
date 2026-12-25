import FermiFarIntervals

namespace HyperbolicBugma.FermiUnitLine
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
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


open HyperbolicBugma.FermiFarIntervals
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi)

def UnitLine (t : LinePoint) : Prop := NN t.s ∧ NN (pneg (retreat t).s)

theorem unit_axis0 : UnitLine (axis 0) := by
  exact ⟨Or.inl rfl,Or.inr (by decide)⟩

theorem unit_axis1 : UnitLine (axis 1) := by
  refine ⟨Or.inr (by decide),Or.inl ?_⟩
  change pneg (retreat (advance axisOrigin)).s=Phi.zero
  rw [retreat_advance]
  rfl

theorem unit_sample {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j≤n) :
    UnitLine (boostSample n j hn hj hjn) :=
  ⟨boostSample_s_nonneg hn hj hjn,retreat_sample_s_nonpos hn hj hjn⟩

end HyperbolicBugma.FermiUnitLine
