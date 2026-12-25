import FermiHorizontalPoint
namespace HyperbolicBugma.FermiHorizontalPointClose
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
theorem point_close (j k : Nat) (hk : k+1≤subdivisions j) :
    closeSq 3 (point j k) (point j (k+1)) := by
  have hN:=subdivisions_pos j
  have h:=horizontal_sample_close (n:=(subdivisions j:Int)) (k:=(k:Int))
    (by omega) (by omega) (by omega) j (subdivisions_square j)
  rw [point_direct j k (by omega),point_direct j (k+1) hk]
  exact close_mono (fermi_future _ _) (fermi_future _ _) (by decide) (by decide) h


end HyperbolicBugma.FermiHorizontalPointClose
