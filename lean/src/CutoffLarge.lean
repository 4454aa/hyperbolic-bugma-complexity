import OldPrefixRadiusBound
namespace HyperbolicBugma.CutoffLarge
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.TailPrefixData
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem cutoff_radius_div_large : ∃ T : Int,(2^140:Int)≤T ∧ lowR stages=512*T := by
  let T:=baseR*(2:Int)^(stages-7)
  have hT : (2^140:Int)≤T := by
    have h:=Int.mul_le_mul_of_nonneg_left (pow2_mono (i:=40) (j:=stages-7) (by unfold stages; omega)) (by decide : 0≤baseR)
    exact Int.le_trans (by decide : (2^140:Int)≤baseR*2^40) h
  refine ⟨T,hT,?_⟩
  unfold T lowR stageLow
  have he : stages+2=(stages-7)+9 := by unfold stages; omega
  rw [he,pow2_add,show (2:Int)^9=512 by decide]
  rw [←Int.mul_assoc,Int.mul_comm (baseR*(2:Int)^(stages-7)) 512]


end HyperbolicBugma.CutoffLarge
