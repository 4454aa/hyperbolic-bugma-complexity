import FermiHorizontalPoint
namespace HyperbolicBugma.FermiHorizontalPointValid
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalNorm

open HyperbolicBugma.FermiHorizontalPoint
theorem point_valid (j k : Nat) : (point j k).k.positive=true ∧ NN ((dot (point j k) (point j k)).sub Phi.one) := by
  exact horizontal_sample_valid (n:=(subdivisions j:Int)) (k:=(min k (subdivisions j):Nat)) (by have h:=subdivisions_pos j; omega) (by omega)
    (by have h:=Nat.min_le_right k (subdivisions j); omega) j


end HyperbolicBugma.FermiHorizontalPointValid
