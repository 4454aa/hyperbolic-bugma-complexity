import CutArmBundle
import CutArmRayStrong
import StrongArmClear
import AnnulusRadiusBounds

namespace HyperbolicBugma.CutEnvelopeRadius
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AnnulusArithmetic HyperbolicBugma.DyadicAnnulus
open HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutEndpointBridge HyperbolicBugma.CutSampleData
open HyperbolicBugma.TailPrefixData HyperbolicBugma.CutRouteBridge HyperbolicBugma.CutArmRay
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.LorentzCone HyperbolicBugma.ActualChartRoutes HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.MetricDiscretization HyperbolicBugma.SamplePolynomial HyperbolicBugma.ComputedEdges
open HyperbolicBugma.FermiAllCardinals HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FullArmSeparation HyperbolicBugma.CompleteArmTailExclusion
open HyperbolicBugma.ActualArmPairClear HyperbolicBugma.CutTailExclusion HyperbolicBugma.OriginGuard


open HyperbolicBugma.CutArmBundle HyperbolicBugma.CutArmRayStrong HyperbolicBugma.StrongArmClear
open HyperbolicBugma.AnnulusRadiusBounds
open HyperbolicBugma.FieldMetric (close_triangle close_mono close_symm not_close_far)

theorem envelope_radius_le {G a b : Int} (e : EnvelopeSample G a b) :
    e.radius≤lowR stages := by
  exact Int.le_trans e.rhi (by
    unfold stageHigh lowR stageLow
    exact Int.mul_le_mul_of_nonneg_left (pow2_mono (by have :=e.jlt; omega)) (by decide))

theorem cutoff_radius_div : ∃ T : Int,1≤T ∧ lowR stages=4096*T := by
  let T:=baseR*(2:Int)^(stages-10)
  have hT : 0<T:=Int.mul_pos (by decide) (pow2_pos _)
  refine ⟨T,by omega,?_⟩
  unfold T lowR stageLow
  have he : stages+2=(stages-10)+12 := by unfold stages; omega
  rw [he,pow2_add,show (2:Int)^12=4096 by decide]
  rw [←Int.mul_assoc,Int.mul_comm (baseR*(2:Int)^(stages-10)) 4096]

end HyperbolicBugma.CutEnvelopeRadius
