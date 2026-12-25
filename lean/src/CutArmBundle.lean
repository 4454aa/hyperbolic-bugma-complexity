import CutArmRay
import ActualArmPairClear
import SamplePolynomial

namespace HyperbolicBugma.CutArmBundle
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

theorem adequate_width : ∃ W : Int, 0<W ∧ lowR stages≤annDen (scaleG W) := by
  let W:=lowR stages
  have hW : 1≤W:=low_ge _
  have hD : 1≤angleDen := by decide
  have hst : 1≤(stages:Int) := by decide
  have h1:=Int.mul_le_mul_of_nonneg_right hst (by omega : 0≤W)
  rw [Int.one_mul] at h1
  have h2:=Int.mul_le_mul_of_nonneg_left hD (Int.mul_nonneg (by omega : 0≤(stages:Int)) (by omega : 0≤W))
  rw [Int.mul_one] at h2
  refine ⟨W,by omega,?_⟩
  rw [annDen_scaled]
  exact Int.le_trans h1 h2

def allSamples (W : Int) (hW : 0<W) (lock : Bool) : List RationalPoint :=
  originChart::((List.finRange 4).flatMap fun i =>
    arm W hW lock i ++ (cutPrefix lock i).map fun p=>cayley (disk p))

theorem allSamples_arm {W : Int} {hW : 0<W} {lock : Bool} {i : Fin 4} {p : RationalPoint}
    (hp : p∈arm W hW lock i) : p∈allSamples W hW lock := by
  unfold allSamples
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  have hm : ∀ j : Fin 4,j∈List.finRange 4 := by decide
  exact ⟨i,hm i,List.mem_append.mpr (Or.inl hp)⟩

theorem allSamples_old {W : Int} {hW : 0<W} {lock : Bool} {i : Fin 4} {j : Nat}
    (hj : j<(cutPrefix lock i).length) : cayley (disk (cutPrefix lock i)[j]!)∈allSamples W hW lock := by
  unfold allSamples
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  have hm : ∀ j : Fin 4,j∈List.finRange 4 := by decide
  refine ⟨i,hm i,List.mem_append.mpr (Or.inr ?_)⟩
  apply List.mem_map.mpr
  refine ⟨(cutPrefix lock i)[j]!,?_,rfl⟩
  rw [getElem!_pos (cutPrefix lock i) j hj]
  exact List.getElem_mem hj

theorem allSamples_old_last {W : Int} {hW : 0<W} {lock : Bool} (i : Fin 4) :
    cayley (disk (cutPrefix lock i).getLast!)∈allSamples W hW lock := by
  have hn := prefix_nonempty lock i
  have hj := allSamples_old (W:=W) (hW:=hW) (lock:=lock) (i:=i)
    (j:=(cutPrefix lock i).length-1) (by omega)
  rwa [last_point_eq hn] at hj

theorem small_mono {B C : Nat} {p : RationalPoint} (hB : B≤C) (hp : Small B p) : Small C p :=
  ⟨Nat.le_trans hp.1 hB,Nat.le_trans hp.2.1 hB,Nat.le_trans hp.2.2 hB⟩

/-- Any finite exact chart list admits a common precision. This is
    constructive in the list and does not use a real approximation oracle. -/
theorem finite_small (xs : List RationalPoint) : ∃ B : Nat,∀ p∈xs,Small B p := by
  induction xs with
  | nil=>exact ⟨0,by simp⟩
  | cons p xs ih=>
    obtain ⟨B,hB⟩:=ih
    let C:=max p.x.natAbs (max p.y.natAbs p.d.natAbs)
    have hp : Small C p := ⟨Nat.le_max_left ..,Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩
    refine ⟨max C B,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact small_mono (Nat.le_max_left ..) hp
    · exact small_mono (Nat.le_max_right ..) (hB q h)

theorem allSamples_origin (W : Int) (hW : 0<W) (lock : Bool) :
    originChart∈allSamples W hW lock := by unfold allSamples; exact List.mem_cons_self

/-- Four actual port arms for either original certified lock/crossing
    can all be extended to four distinct straight lattice rays at one
    common precision, pairwise separated by at least six edges and away
    from all foreign old port prefixes. The finite constants here
    depend only on the two fixed gadgets, not on a source input size. -/
theorem complete_arm_bundle (lock : Bool) :
    ∃ ks : Fin 4→Nat,∃ xs : Fin 4→List Vec,
      (∀ i,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter (ks i))) (xs i)) ∧
      (∀ i k : Fin 4,i<k→∀ u∈xs i,∀ v∈xs k,∀ d≤5,¬Walk u v d) ∧
      (∀ i k : Fin 4,i≠k→∀ j, j<(cutPrefix lock i).length→∀ u∈xs k,∀ d≤5,¬Walk u (oldCenter lock i j) d) ∧
      (∀ i,∀ u∈xs i,∀ v∈(if lock then
          HyperbolicBugma.TailData.lockGadget.core ++ HyperbolicBugma.TailData.lockGadget.walls else
          HyperbolicBugma.TailData.crossGadget.core ++ HyperbolicBugma.TailData.crossGadget.walls),
        ∀ d≤2,¬Walk v u d) := by
  classical
  obtain ⟨W,hW,hD⟩:=adequate_width
  obtain ⟨B,hB⟩ := finite_small (allSamples W hW lock)
  obtain ⟨q,hq,hd,hs,hsize⟩:=uniform_scale B
  let n := SamplePolynomial.precision B
  have hn : 1≤(n:Int) := by have h:=precision_pos B; omega
  have hq0 : 0≤(q:Int) := by omega
  have hpair : ∀ p r : RationalPoint,p∈allSamples W hW lock→r∈allSamples W hW lock→6*((spatial p r).natAbs:Int)≤(n:Int) :=
    fun p r hp hr => hsize p r (hB p hp) (hB r hr)
  have existsArm (i : Fin 4) := actual_cut_to_ray hW lock i hD hn hq0 hd hs
    (hpair _ _ (allSamples_old_last i) (allSamples_old_last i))
    (fun p hp r hr => hpair p r (allSamples_arm hp) (allSamples_arm hr))
  let ks : Fin 4→Nat := fun i=>Classical.choose (existsArm i)
  let xs : Fin 4→List Vec := fun i=>Classical.choose (Classical.choose_spec (existsArm i))
  have specs (i : Fin 4) := Classical.choose_spec (Classical.choose_spec (existsArm i))
  have htube (i : Fin 4) (u : Vec) (hu : u∈xs i) : dot u u=Phi.one ∧ Future u ∧
      ∃ p∈arm W hW lock i,closeSq 192 u (fieldSample p n q) :=
    (specs i).2.2 u hu
  refine ⟨ks,xs,fun i=>(specs i).1,?_,?_,?_⟩
  · intro i k hik u hu v hv d hd'
    obtain ⟨_,_,p,hp,hup⟩:=htube i u hu
    obtain ⟨_,_,r,hr,hvr⟩:=htube k v hv
    exact actual_arms_no_walk lock hik hD hp hr hn hd hs
      (hpair p p (allSamples_arm hp) (allSamples_arm hp))
      (hpair r r (allSamples_arm hr) (allSamples_arm hr))
      (hpair p r (allSamples_arm hp) (allSamples_arm hr)) hup hvr hd'
  · intro i k hik j hj u hu d hd'
    obtain ⟨_,_,p,hp,hup⟩:=htube k u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    let r:=cayley (disk (cutPrefix lock i)[j]!)
    have hr : r∈allSamples W hW lock := allSamples_old hj
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p r (allSamples_arm hp) hr
    have hrr:=hpair r r hr hr
    rw [he] at hpp hpr hup
    exact field_prefix_no_walk_envelope hW lock hik hj e (B:=0) hn hq0 hd hs hpp hrr hpr hup hd'
  · intro i u hu v hv d hd'
    obtain ⟨_,_,p,hp,hup⟩:=htube i u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    have hR : (2^100:Int)≤e.radius:=Int.le_trans (stageLow_ge _) e.rlo
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p originChart (allSamples_arm hp) (allSamples_origin W hW lock)
    have hrr:=hpair originChart originChart (allSamples_origin W hW lock) (allSamples_origin W hW lock)
    have he' : p=cayley (radial (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius (by omega)) := he
    rw [he'] at hpp hpr hup
    have hfar:=annulus_origin_far (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius hR hn hd hs hpp hrr hpr
    obtain ⟨hf,hvalid⟩:=sample_valid _ (by omega : 0<(n:Int)) hd
    have hguard : guardChecked v=true := by
      cases lock
      · exact List.all_eq_true.mp cross_guard_radius v hv
      · exact List.all_eq_true.mp lock_guard_radius v hv
    exact annulus_no_guard_room (HyperbolicBugma.FieldMetric.sample_future hf hvalid) hup hfar hguard hd'

end HyperbolicBugma.CutArmBundle
