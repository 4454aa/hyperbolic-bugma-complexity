import FermiHorizontalMetric
import FermiHorizontalNorm

namespace HyperbolicBugma.FermiHorizontalPoint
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

/-- Proof-free raw coordinates avoid reducing dependent certificate fields
    during executable list construction. -/
def rawPoint (r : LinePoint) (n k : Int) : Vec :=
  let a := (Z k).mul A
  let b := Z n
  ⟨(paramC a b).mul r.c,(paramS a b).mul r.c,(paramD a b).mul r.s⟩

def point (j k : Nat) : Vec :=
  rawPoint (row j) (subdivisions j) (min k (subdivisions j):Nat)

theorem point_direct_raw (j k : Nat) (hk : k≤subdivisions j) :
    point j k=rawPoint (row j) (subdivisions j) k := by
  unfold point
  rw [Nat.min_eq_left hk]

theorem point_direct (j k : Nat) (hk : k≤subdivisions j) :
    point j k=fermi (boostSample (subdivisions j) k (by have h:=subdivisions_pos j; omega)
      (by omega) (by omega)) (row j) := by
  exact point_direct_raw j k hk


end HyperbolicBugma.FermiHorizontalPoint
