import CutArmBundle
import CutArmRayStrong
import StrongArmClear
import CutEnvelopeRadius
import AnnulusRadiusSharp
import StrongOldTailExclusion
import StrongOriginGuard

namespace HyperbolicBugma.CutArmQueryBundle
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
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
open HyperbolicBugma.AnnulusRadiusBounds HyperbolicBugma.CutEnvelopeRadius
open HyperbolicBugma.StrongOldTailExclusion HyperbolicBugma.StrongOriginGuard
open HyperbolicBugma.FieldMetric (close_triangle close_mono close_symm not_close_far)
theorem complete_arm_query_bundle (lock : Bool) {T : Int} (hT : 1≤T) (hR : lowR stages=512*T) :
    ∃ ks : Fin 4→Nat,∃ xs : Fin 4→List Vec,
      (∀ i,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter (ks i))) (xs i)) ∧
      (∀ i k : Fin 4,i<k→∀ u∈xs i,∀ v∈xs k,¬closeSq (2^60) u v) ∧
      (∀ i,∀ u∈xs i,Future u ∧ dot u u=Phi.one ∧ closeSq (768*lowR stages) HyperbolicBugma.RoomTransport.unitK u) ∧
      (∀ i,∀ u∈xs i,¬closeSq (2^88) HyperbolicBugma.RoomTransport.unitK u) ∧
      (∀ i,¬closeSq T HyperbolicBugma.RoomTransport.unitK (shift (cardFrame (cutSector lock i)) (eastCenter (ks i)))) ∧
      (∀ i k : Fin 4,i≠k→∀ j, j<(cutPrefix lock i).length→∀ u∈xs k,¬closeSq (4^9) u (oldCenter lock i j)) ∧
      (∀ i,∀ u∈xs i,∀ v∈(if lock then
          HyperbolicBugma.TailData.lockGadget.core ++ HyperbolicBugma.TailData.lockGadget.walls else
          HyperbolicBugma.TailData.crossGadget.core ++ HyperbolicBugma.TailData.crossGadget.walls),
        ¬closeSq (4^9) v u) := by
  classical
  obtain ⟨W,hW,hD⟩:=adequate_width
  obtain ⟨B,hB⟩ := finite_small (allSamples W hW lock)
  obtain ⟨q,hq,hd,hs,hsize⟩:=uniform_scale B
  let n := SamplePolynomial.precision B
  have hn : 1≤(n:Int) := by have h:=precision_pos B; omega
  have hq0 : 0≤(q:Int) := by omega
  have hpair : ∀ p r : RationalPoint,p∈allSamples W hW lock→r∈allSamples W hW lock→6*((spatial p r).natAbs:Int)≤(n:Int) :=
    fun p r hp hr => hsize p r (hB p hp) (hB r hr)
  have existsArm (i : Fin 4) := actual_cut_to_ray_strong hW lock i hD hn hq0 hd hs
    (hpair _ _ (allSamples_old_last i) (allSamples_old_last i))
    (fun p hp r hr => hpair p r (allSamples_arm hp) (allSamples_arm hr))
  let ks : Fin 4→Nat := fun i=>Classical.choose (existsArm i)
  let xs : Fin 4→List Vec := fun i=>Classical.choose (Classical.choose_spec (existsArm i))
  have specs (i : Fin 4) := Classical.choose_spec (Classical.choose_spec (existsArm i))
  have htube (i : Fin 4) (u : Vec) (hu : u∈xs i) : dot u u=Phi.one ∧ Future u ∧
      ∃ p∈arm W hW lock i,closeSq 192 u (fieldSample p n q) :=
    (specs i).2.2.2 u hu
  refine ⟨ks,xs,fun i=>(specs i).1,?_,?_,?_,?_,?_,?_⟩
  · intro i k hik u hu v hv
    obtain ⟨_,huF,p,hp,hup⟩:=htube i u hu
    obtain ⟨_,hvF,r,hr,hvr⟩:=htube k v hv
    exact actual_arms_far lock hik hD hp hr hn hd hs
      (hpair p p (allSamples_arm hp) (allSamples_arm hp))
      (hpair r r (allSamples_arm hr) (allSamples_arm hr))
      (hpair p r (allSamples_arm hp) (allSamples_arm hr)) hup hvr huF hvF
  · intro i u hu
    obtain ⟨hun,huF,p,hp,hup⟩:=htube i u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    have hrad:=envelope_radius_le e
    have hpos : 1≤e.radius := by have h:=stageLow_ge e.j; have h':=e.rlo; omega
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p originChart (allSamples_arm hp) (allSamples_origin W hW lock)
    have hrr:=hpair originChart originChart (allSamples_origin W hW lock) (allSamples_origin W hW lock)
    have he' : p=cayley (radial (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius hpos) := he
    rw [he'] at hpp hpr hup
    have hnear:=annulus_origin_upper (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius hpos hn hd hs hpp hrr hpr
    obtain ⟨hf,hvalid⟩:=sample_valid _ (by omega : 0<(n:Int)) hd
    have hF:=HyperbolicBugma.FieldMetric.sample_future hf hvalid
    refine ⟨huF,hun,?_⟩
    have hclose:=close_triangle huF hF unitK_future hup hnear
    have hnon : 0≤2*192*(e.radius+1) := by omega
    have hcomp : 2*192*(e.radius+1)≤768*lowR stages := by
      rw [hR] at hrad ⊢
      omega
    exact close_symm (close_mono huF unitK_future hnon hcomp hclose)
  · intro i u hu hclose
    obtain ⟨_,huF,p,hp,hup⟩:=htube i u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    have hrad : (2^100:Int)≤e.radius:=Int.le_trans (stageLow_ge _) e.rlo
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p originChart (allSamples_arm hp) (allSamples_origin W hW lock)
    have hrr:=hpair originChart originChart (allSamples_origin W hW lock) (allSamples_origin W hW lock)
    have he' : p=cayley (radial (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius (by omega)) := he
    rw [he'] at hpp hpr hup
    have hfar:=HyperbolicBugma.AnnulusRadiusSharp.annulus_origin_lower_sharp (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius (2^97) (by decide) (by omega) hn hd hs hpp hrr hpr
    obtain ⟨hf,hvalid⟩:=sample_valid _ (by omega : 0<(n:Int)) hd
    have hF:=HyperbolicBugma.FieldMetric.sample_future hf hvalid
    have hh:=close_triangle unitK_future huF hF hclose hup
    exact not_close_far (far_symm hfar) (close_mono unitK_future hF (by decide) (by decide) hh)
  · intro i hclose
    let p:=finalPoint W hW lock i
    have hp:=endpoint_mem (arm_route W hW lock i hD)
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p originChart (allSamples_arm hp) (allSamples_origin W hW lock)
    have hrr:=hpair originChart originChart (allSamples_origin W hW lock) (allSamples_origin W hW lock)
    have hnear:closeSq 32 (shift (cardFrame (cutSector lock i)) (eastCenter (ks i))) (fieldSample p n q):=(specs i).2.2.1
    have hF := (htube i _ (endpoint_mem (specs i).1)).2.1
    obtain ⟨hf,hvalid⟩:=sample_valid p (by omega : 0<(n:Int)) hd
    have hpF:=HyperbolicBugma.FieldMetric.sample_future hf hvalid
    have hclose' := close_triangle unitK_future hF hpF hclose hnear
    have he : p=cayley (radial (angle (annAngle stages (W*cutStart lock i) (W*cutEnd lock i)) (annDen (scaleG W))
      (annDen_pos (scaleG_pos hW))) (lowR stages) (low_ge stages)) := rfl
    rw [he] at hpp hpr hclose'
    have hRB : 8*(64*T)≤lowR stages := by rw [hR]; omega
    have hfar:=HyperbolicBugma.AnnulusRadiusSharp.annulus_origin_lower_sharp (angle (annAngle stages (W*cutStart lock i) (W*cutEnd lock i)) (annDen (scaleG W))
      (annDen_pos (scaleG_pos hW))) (lowR stages) (64*T) (by omega) hRB hn hd hs hpp hrr hpr
    exact not_close_far hfar (close_symm (by simpa only [show 2*T*32=64*T by omega] using hclose'))
  · intro i k hik j hj u hu
    obtain ⟨_,huF,p,hp,hup⟩:=htube k u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    let r:=cayley (disk (cutPrefix lock i)[j]!)
    have hr : r∈allSamples W hW lock := allSamples_old hj
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p r (allSamples_arm hp) hr
    have hrr:=hpair r r hr hr
    rw [he] at hpp hpr hup
    exact field_prefix_far_envelope hW lock hik hj e (B:=0) hn hq0 hd hs hpp hrr hpr hup huF
  · intro i u hu v hv
    obtain ⟨_,huF,p,hp,hup⟩:=htube i u hu
    obtain ⟨e,he⟩:=arm_envelope hD hp
    have hR : (2^100:Int)≤e.radius:=Int.le_trans (stageLow_ge _) e.rlo
    have hpp:=hpair p p (allSamples_arm hp) (allSamples_arm hp)
    have hpr:=hpair p originChart (allSamples_arm hp) (allSamples_origin W hW lock)
    have hrr:=hpair originChart originChart (allSamples_origin W hW lock) (allSamples_origin W hW lock)
    have he' : p=cayley (radial (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius (by omega)) := he
    rw [he'] at hpp hpr hup
    have hfar:=HyperbolicBugma.AnnulusRadiusSharp.annulus_origin_lower_sharp (angle e.num (annDen (scaleG W)) (annDen_pos (scaleG_pos hW))) e.radius (2^97) (by decide) (by omega) hn hd hs hpp hrr hpr
    obtain ⟨hf,hvalid⟩:=sample_valid _ (by omega : 0<(n:Int)) hd
    have hguard : guardChecked69 v=true := by
      cases lock
      · exact List.all_eq_true.mp cross_guard_radius69 v hv
      · exact List.all_eq_true.mp lock_guard_radius69 v hv
    exact annulus_guard_far (HyperbolicBugma.FieldMetric.sample_future hf hvalid) huF hup hfar hguard


end HyperbolicBugma.CutArmQueryBundle
