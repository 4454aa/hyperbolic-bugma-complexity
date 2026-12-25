import CutTailExclusion
import OldTailEnvelope
namespace HyperbolicBugma.CompleteArmTailExclusion
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.GeneralAnnulusSeparation HyperbolicBugma.OldTailChartExclusion
open HyperbolicBugma.AnnulusRescale HyperbolicBugma.CompleteCutArms
open HyperbolicBugma.TailOldCompatibility HyperbolicBugma.TailPrefixData HyperbolicBugma.CutSampleData
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.TailPrefixSpec
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins
open HyperbolicBugma.SamplePolynomial HyperbolicBugma.SampleTransfer
open HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone HyperbolicBugma.ComputedEdges

open HyperbolicBugma.CutTailExclusion HyperbolicBugma.FullArmSeparation HyperbolicBugma.OldTailEnvelope
theorem prefix_separated_from_envelope {W : Int} (hW : 0<W) (lock : Bool)
    {i k : Fin 4} (hik : i≠k) {j : Nat} (hj : j<(cutPrefix lock i).length)
    (p : EnvelopeSample (scaleG W) (W*cutStart lock k) (W*cutEnd lock k)) :
    (2^60)*hden (envPoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!))<
      hnum (envPoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!)) := by
  let x := (cutPrefix lock i)[j]!
  have hx := old_prefix_compatible lock i hj
  have hsc:=lift_scaled hW lock k x hx
  have hC : 0<(stages:Int)*W := Int.mul_pos (by decide) hW
  have hscale:=Int.mul_pos (Int.mul_pos hC hC) (Int.mul_pos hC hC)
  have hgap : x.radius<2^16 ∨
    (4*(stages:Int)*scaleG W≤liftOld W lock k x-(stages:Int)*(W*cutStart lock k) ∧
      liftOld W lock k x-(stages:Int)*(W*cutStart lock k)≤4*annDen (scaleG W)-4*(stages:Int)*scaleG W) ∨
    (4*(stages:Int)*scaleG W≤(stages:Int)*(W*cutStart lock k)-liftOld W lock k x ∧
      (stages:Int)*(W*cutStart lock k)-liftOld W lock k x≤4*annDen (scaleG W)-4*(stages:Int)*scaleG W) := by
    by_cases hs : x.radius<2^16
    · exact Or.inl hs
    · exact Or.inr (lift_gap hW lock k x (foreign_gap lock hik hj (by change ¬x.radius < 2^16 at hs; exact Int.le_of_not_gt hs)))
  have hfar:=old_tail_envelope_far (scaleG_pos hW) x.rpos (compatible_spec hx).2.2.2.2.1
    (scale_shift hW lock k).1 (scale_shift hW lock k).2 p hgap
  exact (chart_far_rescale_right hscale hsc).mp hfar

/-- The homogeneous new annulus tube, including room thickening, is
    separated from every member of a foreign actual finite cutPrefix. -/
theorem field_prefix_no_walk_envelope {W : Int} (hW : 0<W) (lock : Bool)
    {i k : Fin 4} (hik : i≠k) {j : Nat} (hj : j<(cutPrefix lock i).length)
    (p : EnvelopeSample (scaleG W) (W*cutStart lock k) (W*cutEnd lock k))
    {n q B : Int} (hn : 1≤n) (hq : 0≤q) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (envPoint p (scaleG_pos hW)) (envPoint p (scaleG_pos hW))).natAbs:Int)≤n)
    (hx : 6*((spatial (cayley (disk (cutPrefix lock i)[j]!)) (cayley (disk (cutPrefix lock i)[j]!))).natAbs:Int)≤n)
    (hpx : 6*((spatial (envPoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!))).natAbs:Int)≤n)
    {u : Vec} (hu : closeSq 192 u (fieldSample (envPoint p (scaleG_pos hW)) n q))
    {d : Nat} (hsteps : d≤5) : ¬Walk u (oldCenter lock i j) d := by
  let s:=envPoint p (scaleG_pos hW)
  let x:=cayley (disk (cutPrefix lock i)[j]!)
  let v:=oldCenter lock i j
  have hchart:=prefix_separated_from_envelope hW lock hik hj p
  change (2^60)*hden s x<hnum s x at hchart
  have hfar : farSq (2^58) (fieldSample s n q) (fieldSample x n q) := by
    apply transfer_far hn hd hs s x hp hx hpx (by decide)
    rw [weight_product]
    change 4*(2^58:Int)*(2*hden s x)<2*hnum s x
    rw [←Int.mul_assoc,show 4*(2^58:Int)*2=2*(2^60) by decide,Int.mul_assoc]
    omega
  obtain ⟨fsp,fsn⟩:=sample_valid s (by omega : 0<n) hd
  obtain ⟨fxp,fxn⟩:=sample_valid x (by omega : 0<n) hd
  have hsf:=sample_future fsp fsn
  have hxf:=sample_future fxp fxn
  have hRel : 6*((spatial x x).natAbs:Int)≤n*(weight x*weight x) := by
    have hw := weight_pos x
    have h1:=Int.mul_le_mul_of_nonneg_left (show 1≤weight x*weight x by
      have h:=Int.mul_pos hw hw; omega) (show 0≤n by omega)
    rw [Int.mul_one] at h1
    exact Int.le_trans hx h1
  obtain ⟨hvF,hvc⟩ := prefix_at_fresh_precision (old_prefix_close lock i hj)
    (old_prefix_compatible lock i hj) hn hq hd hs hRel
  intro hwalk
  obtain ⟨huF,hvF',hwalkclose⟩:=walk_close hwalk
  have hpow : (4:Int)^d≤4^5 := by
    have hfin : ∀ m : Fin 6,(4:Int)^m.val≤4^5 := by decide
    exact hfin ⟨d,by omega⟩
  have hpow0 : (0:Int)≤4^d := by
    have hfin : ∀ m : Fin 6,(0:Int)≤4^m.val := by decide
    exact hfin ⟨d,by omega⟩
  have h1:=close_mono huF hvF hpow0 hpow hwalkclose
  have h2:=close_triangle hsf huF hvF (close_symm hu) h1
  have h3:=close_triangle hsf hvF hxf h2 (close_symm hvc)
  have h4:=close_mono hsf hxf (by decide : (0:Int)≤2*(2*192*(4^5))*8)
    (by decide : (2*(2*192*(4^5))*8:Int)≤2^58) h3
  exact not_close_far hfar h4


end HyperbolicBugma.CompleteArmTailExclusion
