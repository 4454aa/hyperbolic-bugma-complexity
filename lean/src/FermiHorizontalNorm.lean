import FermiHorizontalMetric
namespace HyperbolicBugma.FermiHorizontalNorm
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters

open HyperbolicBugma.FermiHorizontalMetric
theorem boost_den_ge_one {n k : Int} (hn : 2≤n) (hk : 0≤k) (hkn : k≤n) :
    Le Phi.one (boostSample n k (by omega) hk hkn).d := by
  have h:=parameter_d_lower (by omega : 0<n) hk hkn
  have hs:=Int.mul_self_le_mul_self (by decide : (0:Int)≤2) hn
  have hh:=le_trans (le_z (show (2:Int)≤n*n by omega)) h
  rw [show Z 2=(Z 2).mul Phi.one by decide] at hh
  exact le_cancel_left hh (integer_pos 2 (by decide))

theorem horizontal_sample_valid {n k : Int} (hn : 2≤n) (hk : 0≤k) (hkn : k≤n) (j : Nat) :
    let p:=fermi (boostSample n k (by omega) hk hkn) (row j)
    p.k.positive=true ∧ NN ((dot p p).sub Phi.one) := by
  let t:=boostSample n k (by omega) hk hkn
  let r:=row j
  change (fermi t r).k.positive=true ∧ NN ((dot (fermi t r) (fermi t r)).sub Phi.one)
  refine ⟨(fermi_future t r).1,?_⟩
  rw [fermi_norm]
  have he : denom t r=t.d := by unfold denom r; rw [row_d,pmul_one]
  rw [he]
  have hh:=le_sq (boost_den_ge_one hn hk hkn) (Or.inr (by decide : Phi.one.positive=true)) (Or.inr t.dpos)
  exact hh

end HyperbolicBugma.FermiHorizontalNorm
