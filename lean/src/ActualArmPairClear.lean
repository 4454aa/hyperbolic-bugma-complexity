import FullArmSeparation
import ComputedEdges
import SampleTransfer
namespace HyperbolicBugma.ActualArmPairClear
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AnnulusArithmetic HyperbolicBugma.DyadicAnnulus
open HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.FullArmSeparation
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.LorentzCone HyperbolicBugma.SampleTransfer HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges

/-- Any thickened pair of actual complete port-arm routes is separated
    by at least six original edges, not merely disjoint as a chart. -/
theorem actual_arms_no_walk {W : Int} {hW : 0<W} (lock : Bool)
    {i k : Fin 4} (hik : i<k) (hD : lowR stages≤annDen (scaleG W))
    {p r : RationalPoint} (hp : p∈arm W hW lock i) (hr : r∈arm W hW lock k)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hsp : 6*((spatial p p).natAbs:Int)≤n) (hsr : 6*((spatial r r).natAbs:Int)≤n)
    (hspr : 6*((spatial p r).natAbs:Int)≤n)
    {u v : Vec} (hu : closeSq 192 u (fieldSample p n q)) (hv : closeSq 192 v (fieldSample r n q))
    {d : Nat} (hsteps : d≤5) : ¬Walk u v d := by
  have hchart:=complete_arm_far lock hik hD hp hr
  have hchart' : (2^80)*hden p r<hnum p r :=
    (HyperbolicBugma.OldTailChartExclusion.chart_far_symm).mp hchart
  have hfar : farSq (2^78) (fieldSample p n q) (fieldSample r n q) := by
    apply transfer_far hn hd hs p r hsp hsr hspr (by decide)
    rw [weight_product]
    change 4*(2^78:Int)*(2*hden p r)<2*hnum p r
    rw [←Int.mul_assoc,show 4*(2^78:Int)*2=2*(2^80) by decide,Int.mul_assoc]
    omega
  obtain ⟨hfp,hfn⟩:=sample_valid p (by omega : 0<n) hd
  obtain ⟨hgp,hgn⟩:=sample_valid r (by omega : 0<n) hd
  have hpf:=sample_future hfp hfn
  have hrf:=sample_future hgp hgn
  intro hw
  obtain ⟨huF,hvF,hwalk⟩:=walk_close hw
  have hpow : (4:Int)^d≤4^5 := by
    have hfin : ∀ m : Fin 6,(4:Int)^m.val≤4^5 := by decide
    exact hfin ⟨d,by omega⟩
  have hpow0 : (0:Int)≤4^d := by
    have hfin : ∀ m : Fin 6,(0:Int)≤4^m.val := by decide
    exact hfin ⟨d,by omega⟩
  have hv' := close_mono huF hvF hpow0 hpow hwalk
  have h1:=close_triangle hpf huF hvF (close_symm hu) hv'
  have h2:=close_triangle hpf hvF hrf h1 hv
  have h3:=close_mono hpf hrf (by decide : (0:Int)≤2*(2*192*(4^5))*192)
    (by decide : (2*(2*192*(4^5))*192:Int)≤2^78) h2
  exact not_close_far hfar h3

end HyperbolicBugma.ActualArmPairClear
