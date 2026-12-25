import FiniteRouteList
import FermiHorizontalPointValid
import FermiHorizontalPointClose
namespace HyperbolicBugma.FermiHorizontalListSplit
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

open HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FiniteRouteList

def samples (j k n : Nat) : List Vec := steps (point j) n k

theorem samples_length (j k n : Nat) : (samples j k n).length=n+1 :=
  steps_length (point j) n k

theorem samples_route (j k n : Nat) (h : k+n≤subdivisions j) :
    Route (closeSq 3) (point j k) (point j (k+n)) (samples j k n) :=
  steps_route (E:=closeSq 3) (point j) n k
    (fun l hl hl' =>point_close j l (by omega))

theorem samples_valid (j k n : Nat) : ∀ p∈samples j k n,p.k.positive=true ∧ NN ((dot p p).sub Phi.one) := by
  intro p hp
  obtain ⟨l,_,_,rfl⟩:=steps_member (point j) n k hp
  exact point_valid j l

/-- Complete actual original-lattice path covering one horizontal
    boost at the chosen row, with explicit fixed sample budget. -/
theorem original_horizontal_route (j : Nat) :
    ∃ xs,Route originalEdge (nearest (point j 0)) (nearest (point j (subdivisions j))) xs ∧
      xs.length≤(subdivisions j+1)*localBudget ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        ∃ p∈samples j 0 (subdivisions j),closeSq 192 w p := by
  have hr:=samples_route j 0 (subdivisions j) (by omega)
  have hr' : Route (closeSq 3) (point j 0) (point j (subdivisions j)) (samples j 0 (subdivisions j)) := by
    simpa only [Nat.zero_add] using hr
  obtain ⟨xs,hx,hlen,hm⟩:=lift_fermi_route hr' (samples_valid j 0 (subdivisions j))
  rw [samples_length] at hlen
  exact ⟨xs,hx,hlen,hm⟩

end HyperbolicBugma.FermiHorizontalListSplit
