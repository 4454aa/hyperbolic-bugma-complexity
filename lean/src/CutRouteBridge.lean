import CompleteCutArms
import ActualChartRoutes
import CutTailExclusion
import OriginGuard

namespace HyperbolicBugma.CutRouteBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.AnnulusRescale HyperbolicBugma.CompleteCutArms
open HyperbolicBugma.TailOldCompatibility HyperbolicBugma.TailPrefixData HyperbolicBugma.CutSampleData
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.MetricDiscretization HyperbolicBugma.CutTailExclusion
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins HyperbolicBugma.FieldMetric
open HyperbolicBugma.LorentzCone HyperbolicBugma.ActualChartRoutes HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.ActualSampleRoutes HyperbolicBugma.BoundedCenterSearch

theorem close_scale_right {u v : Vec} {K c : Int} (hc : 0<c) :
    closeSq K u (Vec.scale (Z c) v) ↔ closeSq K u v := by
  unfold closeSq
  rw [dot_scale_right,dot_scale_left,dot_scale_right,sq_mul]
  have he : (Z (K*K)).mul ((dot u u).mul ((Z c).mul ((Z c).mul (dot v v))))=
      (sq (Z c)).mul ((Z (K*K)).mul ((dot u u).mul (dot v v))) := by
    unfold sq
    simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he]
  have hpos:=positive_mul (integer_pos c hc) (integer_pos c hc)
  constructor
  · exact fun h=>le_cancel_left h hpos
  · exact fun h=>le_mul_left h (Or.inr hpos)

theorem firstPoint_scaled {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4)
    (hx : compatible (cutPrefix lock i).getLast! = true) :
    ChartScaled ((((stages:Int)*W)*((stages:Int)*W))*(((stages:Int)*W)*((stages:Int)*W)))
      (cayley (disk (cutPrefix lock i).getLast!)) (firstPoint W hW lock i) := by
  let C:=(stages:Int)*W
  have hC : 0<C := Int.mul_pos (by decide) hW
  let x:=(cutPrefix lock i).getLast!
  have h:=lift_scaled hW lock i x hx
  have hnum : liftOld W lock i x=annAngle 0 (W*cutStart lock i) (W*cutEnd lock i) := by
    unfold liftOld x
    rw [←old_lift lock i,annAngle_zero]
    ac_rfl
  have hR := (common_cut_end lock i).2.1
  rw [hnum] at h
  simpa only [firstPoint,hR,x] using h

theorem prefix_nonempty (lock : Bool) (i : Fin 4) : 0<(cutPrefix lock i).length := by
  have h : ∀ l : Bool,∀ a : Fin 4,0<(cutPrefix l a).length := by native_decide
  exact h lock i

theorem last_point_eq {A : Type} [Inhabited A] {xs : List A} (hn : 0<xs.length) :
    xs[xs.length-1]! = xs.getLast! := by
  induction xs with
  | nil=>simp at hn
  | cons a as ih=>
    cases as with
    | nil=>rfl
    | cons b bs=>
      have h := ih (by simp)
      simp only [List.length_cons] at h ⊢
      rw [show (bs.length+1+1)-1=bs.length+1 by omega]
      simpa using h

theorem cutoff_close_at_first {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4)
    {n q : Int} (hn : 1≤n) (hq : 0≤q)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hOld : 6*((spatial (cayley (disk (cutPrefix lock i).getLast!))
      (cayley (disk (cutPrefix lock i).getLast!))).natAbs:Int)≤n) :
    Future (cutCell lock i) ∧ closeSq 8 (fieldSample (firstPoint W hW lock i) n q) (cutCell lock i) := by
  let xs:=cutPrefix lock i
  have hlen:=prefix_nonempty lock i
  have hj : xs.length-1<xs.length := by change (cutPrefix lock i).length-1<(cutPrefix lock i).length; omega
  have hlast:=last_point_eq (xs:=xs) hlen
  have hc:=old_prefix_compatible lock i hj
  have hnear:=old_prefix_close lock i hj
  change compatible xs[xs.length-1]! = true at hc
  change checkNear (oldCenter lock i (xs.length-1)) xs[xs.length-1]! = true at hnear
  rw [hlast] at hc hnear
  rw [←(common_cut_end lock i).2.2] at hnear
  let p:=cayley (disk xs.getLast!)
  have hRel : 6*((spatial p p).natAbs:Int)≤n*(weight p*weight p) := by
    have hw:=weight_pos p
    have h1:=Int.mul_le_mul_of_nonneg_left (show 1≤weight p*weight p by
      have hh:=Int.mul_pos hw hw; omega) (show 0≤n by omega)
    rw [Int.mul_one] at h1
    exact Int.le_trans hOld h1
  obtain ⟨hF,hclose⟩:=prefix_at_fresh_precision hnear hc hn hq hd hs hRel
  have hsc:=firstPoint_scaled hW lock i hc
  have hfs:=fieldSample_scaled hsc n q
  have hC : 0<(stages:Int)*W := Int.mul_pos (by decide) hW
  have hD := Int.mul_pos (Int.mul_pos hC hC) (Int.mul_pos hC hC)
  have hh := (close_scale_right (u:=cutCell lock i) (K:=8) (Int.mul_pos hD hD)).mpr (close_symm hclose)
  rw [←hfs] at hh
  exact ⟨hF,close_symm hh⟩

/-- Every complete geometric arm attaches to its exact pre-existing
    lattice cutoff, with no choice of a different port center. -/
theorem actual_cut_arm {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4)
    (hD : lowR stages≤annDen (scaleG W))
    {n q : Int} (hn : 1≤n) (hq : 0≤q)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hOld : 6*((spatial (cayley (disk (cutPrefix lock i).getLast!))
      (cayley (disk (cutPrefix lock i).getLast!))).natAbs:Int)≤n)
    (hsize : ∀ s∈arm W hW lock i,∀ t∈arm W hW lock i,6*((spatial s t).natAbs:Int)≤n) :
    ∃ ys,Route originalEdge (cutCell lock i) (nearest (fieldSample (finalPoint W hW lock i) n q)) ys ∧
      ys.length≤(2*bound 32+1)^6+1+(arm W hW lock i).length*localBudget ∧
      ∀ w∈ys,dot w w=Phi.one ∧ Future w ∧
        ∃ s∈arm W hW lock i,closeSq 192 w (fieldSample s n q) := by
  have hr:=arm_route W hW lock i hD
  have hclose:=cutoff_close_at_first hW lock i hn hq hd hs hOld
  have hnorm : dot (cutCell lock i) (cutCell lock i)=Phi.one := by
    cases lock
    · exact (cross_cut_sheet _).1
    · exact (lock_cut_sheet _).1
  obtain ⟨hp,hn'⟩:=sample_valid (firstPoint W hW lock i) (by omega : 0<n) hd
  obtain ⟨xs,hx,hlen,hm⟩:=join_cutoff hp hn' hnorm hclose.1.1 hclose.2
  obtain ⟨zs,hz,hzlen,hzm⟩:=rational_route hr hn hd hs hsize
  obtain ⟨ys,hy,hylen,hym⟩:=route_append hx hz
  refine ⟨ys,hy,by omega,?_⟩
  intro w hw
  rcases hym w hw with hx|hz
  · obtain ⟨hwn,hwF,hwc⟩:=hm w hx
    exact ⟨hwn,hwF,firstPoint W hW lock i,route_start hr,
      close_mono hwF (sample_future hp hn') (by decide) (by decide) hwc⟩
  · exact hzm w hz

end HyperbolicBugma.CutRouteBridge
