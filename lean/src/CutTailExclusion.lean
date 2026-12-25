import CompleteCutArms
import ComputedEdges
import OriginGuard

namespace HyperbolicBugma.CutTailExclusion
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

theorem old_prefix_compatible (lock : Bool) (i : Fin 4) {j : Nat} (hj : j<(cutPrefix lock i).length) :
    compatible (cutPrefix lock i)[j]! = true := by
  cases lock
  · exact cross_compatible_point _ hj
  · exact lock_compatible_point _ hj

theorem old_prefix_close (lock : Bool) (i : Fin 4) {j : Nat} (hj : j<(cutPrefix lock i).length) :
    checkNear (oldCenter lock i j) (cutPrefix lock i)[j]! = true := by
  cases lock
  · exact (cross_point_spec _ hj).1
  · exact (lock_point_spec _ hj).1

theorem foreign_gap (lock : Bool) {i k : Fin 4} (hik : i≠k) {j : Nat} (hj : j<(cutPrefix lock i).length)
    (hR : (2^16:Int)≤(cutPrefix lock i)[j]!.radius) :
    separated (cutPrefix lock i)[j]! (cutPrefix lock k).getLast! = true := by
  have hik' := fun h=>hik (order_injective lock i k h)
  have hfin : ∀ k : Fin 4,k∈List.finRange 4 := by decide
  cases lock
  · have h := (cross_point_spec (portOrder false i) hj).2
    change (2^16:Int)≤(crossPrefix (portOrder false i))[j]!.radius at hR
    change separated (crossPrefix (portOrder false i))[j]! (crossPrefix (portOrder false k)).getLast! = true
    have h0 : decide ((crossPrefix (portOrder false i))[j]!.radius<2^16)=false :=
      decide_eq_false_iff_not.mpr (by omega)
    rw [h0,Bool.false_or] at h
    have h1:=List.all_eq_true.mp h (portOrder false k) (hfin _)
    have hNe : portOrder false i ≠ portOrder false k := hik'
    have hb : (portOrder false i == portOrder false k)=false := by
      cases he : (portOrder false i == portOrder false k)
      · rfl
      · exact False.elim (hNe (beq_iff_eq.mp he))
    rw [hb,Bool.false_or] at h1
    exact h1
  · have h := (lock_point_spec (portOrder true i) hj).2
    change (2^16:Int)≤(lockPrefix (portOrder true i))[j]!.radius at hR
    change separated (lockPrefix (portOrder true i))[j]! (lockPrefix (portOrder true k)).getLast! = true
    have h0 : decide ((lockPrefix (portOrder true i))[j]!.radius<2^16)=false :=
      decide_eq_false_iff_not.mpr (by omega)
    rw [h0,Bool.false_or] at h
    have h1:=List.all_eq_true.mp h (portOrder true k) (hfin _)
    have hNe : portOrder true i ≠ portOrder true k := hik'
    have hb : (portOrder true i == portOrder true k)=false := by
      cases he : (portOrder true i == portOrder true k)
      · rfl
      · exact False.elim (hNe (beq_iff_eq.mp he))
    rw [hb,Bool.false_or] at h1
    exact h1


theorem separated_signed {x y : RadialAngle} (h : separated x y=true) :
    (4*gapNumerator≤angleNumerator x-angleNumerator y ∧
      angleNumerator x-angleNumerator y≤4*angleDen-4*gapNumerator) ∨
    (4*gapNumerator≤angleNumerator y-angleNumerator x ∧
      angleNumerator y-angleNumerator x≤4*angleDen-4*gapNumerator) := by
  unfold separated at h
  have h' := of_decide_eq_true h
  change 4*gapNumerator≤((angleNumerator x-angleNumerator y).natAbs:Int) ∧
    ((angleNumerator x-angleNumerator y).natAbs:Int)≤4*angleDen-4*gapNumerator at h'
  by_cases hxy : angleNumerator y≤angleNumerator x
  · rw [Int.natAbs_of_nonneg (by omega : 0≤angleNumerator x-angleNumerator y)] at h'
    exact Or.inl h'
  · rw [show angleNumerator x-angleNumerator y=-(angleNumerator y-angleNumerator x) by omega,
      Int.natAbs_neg,Int.natAbs_of_nonneg (by omega : 0≤angleNumerator y-angleNumerator x)] at h'
    exact Or.inr h'

def liftOld (W : Int) (lock : Bool) (target : Fin 4) (x : RadialAngle) : Int :=
  ((stages:Int)*W)*(angleNumerator x+4*angleDen*(cutStart lock target/(4*angleDen)))

theorem lift_gap {W : Int} (hW : 0<W) (lock : Bool) (target : Fin 4) (x : RadialAngle)
    (h : separated x (cutPrefix lock target).getLast! = true) :
    (4*(stages:Int)*scaleG W≤liftOld W lock target x-(stages:Int)*(W*cutStart lock target) ∧
      liftOld W lock target x-(stages:Int)*(W*cutStart lock target)≤4*annDen (scaleG W)-4*(stages:Int)*scaleG W) ∨
    (4*(stages:Int)*scaleG W≤(stages:Int)*(W*cutStart lock target)-liftOld W lock target x ∧
      (stages:Int)*(W*cutStart lock target)-liftOld W lock target x≤4*annDen (scaleG W)-4*(stages:Int)*scaleG W) := by
  let C := (stages:Int)*W
  have hC : 0≤C := Int.mul_nonneg (by decide) (by omega)
  have he : liftOld W lock target x-(stages:Int)*(W*cutStart lock target)=
      C*(angleNumerator x-angleNumerator (cutPrefix lock target).getLast!) := by
    unfold liftOld C
    rw [show (stages:Int)*(W*cutStart lock target)=(stages:Int)*W*cutStart lock target by ac_rfl]
    rw [←Int.mul_sub]
    congr 1
    have h:=old_lift lock target
    omega
  have he' : (stages:Int)*(W*cutStart lock target)-liftOld W lock target x=
      C*(angleNumerator (cutPrefix lock target).getLast!-angleNumerator x) := by
    have hn : C*(angleNumerator (cutPrefix lock target).getLast!-angleNumerator x)=
      -(C*(angleNumerator x-angleNumerator (cutPrefix lock target).getLast!)) := by
      rw [show angleNumerator (cutPrefix lock target).getLast!-angleNumerator x=
        -(angleNumerator x-angleNumerator (cutPrefix lock target).getLast!) by omega,Int.mul_neg]
    omega
  have hLow : C*(4*gapNumerator)=4*(stages:Int)*scaleG W := by unfold C scaleG; ac_rfl
  have hHigh : C*(4*angleDen-4*gapNumerator)=4*annDen (scaleG W)-4*(stages:Int)*scaleG W := by
    rw [Int.mul_sub,hLow,annDen_scaled]
    unfold C
    congr 1
    ac_rfl
  rw [he,he',←hHigh,←hLow]
  rcases separated_signed h with h|h
  · exact Or.inl ⟨Int.mul_le_mul_of_nonneg_left h.1 hC,Int.mul_le_mul_of_nonneg_left h.2 hC⟩
  · exact Or.inr ⟨Int.mul_le_mul_of_nonneg_left h.1 hC,Int.mul_le_mul_of_nonneg_left h.2 hC⟩

theorem lift_scaled {W : Int} (hW : 0<W) (lock : Bool) (target : Fin 4) (x : RadialAngle)
    (hx : compatible x=true) :
    ChartScaled ((((stages:Int)*W)*((stages:Int)*W))*(((stages:Int)*W)*((stages:Int)*W)))
      (cayley (disk x))
      (pointAt (liftOld W lock target x) (annDen (scaleG W)) x.radius (annDen_pos (scaleG_pos hW)) x.rpos) := by
  let C := (stages:Int)*W
  have hC : 0<C := Int.mul_pos (by decide) hW
  have hs := pointAt_scaled
    (angleNumerator x+4*angleDen*(cutStart lock target/(4*angleDen))) angleDen x.radius C (by decide) x.rpos hC
  rw [pointAt_period] at hs
  have hcan:=disk_is_canonical hx
  have hcan' : cayley (disk x)=pointAt (angleNumerator x) angleDen x.radius (by decide) x.rpos := by
    rw [hcan]; rfl
  rw [←hcan'] at hs
  change ChartScaled ((C*C)*(C*C)) (cayley (disk x))
    (pointAt (C*(angleNumerator x+4*angleDen*(cutStart lock target/(4*angleDen)))) (C*angleDen) x.radius _ x.rpos) at hs
  have hden : C*angleDen=annDen (scaleG W) := (annDen_scaled W).symm
  simpa only [hden, liftOld, C] using hs

theorem prefix_separated_from_stage {W : Int} (hW : 0<W) (lock : Bool)
    {i k : Fin 4} (hik : i≠k) {j : Nat} (hj : j<(cutPrefix lock i).length)
    (p : ShiftedSample (scaleG W) (W*cutStart lock k) (W*cutEnd lock k)) :
    (2^60)*hden (samplePoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!))<
      hnum (samplePoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!)) := by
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
  have hfar:=old_tail_chart_far (scaleG_pos hW) x.rpos (compatible_spec hx).2.2.2.2.1
    (scale_shift hW lock k).1 (scale_shift hW lock k).2 p hgap
  exact (chart_far_rescale_right hscale hsc).mp hfar

/-- The homogeneous new annulus tube, including room thickening, is
    separated from every member of a foreign actual finite cutPrefix. -/
theorem field_prefix_no_walk {W : Int} (hW : 0<W) (lock : Bool)
    {i k : Fin 4} (hik : i≠k) {j : Nat} (hj : j<(cutPrefix lock i).length)
    (p : ShiftedSample (scaleG W) (W*cutStart lock k) (W*cutEnd lock k))
    {n q B : Int} (hn : 1≤n) (hq : 0≤q) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2)))
    (hp : 6*((spatial (samplePoint p (scaleG_pos hW)) (samplePoint p (scaleG_pos hW))).natAbs:Int)≤n)
    (hx : 6*((spatial (cayley (disk (cutPrefix lock i)[j]!)) (cayley (disk (cutPrefix lock i)[j]!))).natAbs:Int)≤n)
    (hpx : 6*((spatial (samplePoint p (scaleG_pos hW)) (cayley (disk (cutPrefix lock i)[j]!))).natAbs:Int)≤n)
    {u : Vec} (hu : closeSq 192 u (fieldSample (samplePoint p (scaleG_pos hW)) n q))
    {d : Nat} (hsteps : d≤5) : ¬Walk u (oldCenter lock i j) d := by
  let s:=samplePoint p (scaleG_pos hW)
  let x:=cayley (disk (cutPrefix lock i)[j]!)
  let v:=oldCenter lock i j
  have hchart:=prefix_separated_from_stage hW lock hik hj p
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

end HyperbolicBugma.CutTailExclusion
