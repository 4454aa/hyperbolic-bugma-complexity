import FermiLocalExtensionExact
import CutArmSharpBundle
import OldPrefixRadiusBound

namespace HyperbolicBugma.CutExtendedArms
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumnLine
open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)


open HyperbolicBugma.FermiGridSources (line_c_monoN)
open HyperbolicBugma.FermiStripClearance (line_axis_distance)
open HyperbolicBugma.FermiAxisNearest


open HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiVerticalRoute


open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiEdges HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiShoulderShell
open HyperbolicBugma.ActualArmTransport (transport_route shift_close shift_future)
open HyperbolicBugma.OriginGuard (far_symm)
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiLocalExtension

open HyperbolicBugma.FermiLocalExtensionExact HyperbolicBugma.CardinalRayGap
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmSharpBundle HyperbolicBugma.CutArmRay
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList

theorem cut_sector_injective : ∀ lock : Bool,∀ i k : Fin 4,cutSector lock i=cutSector lock k→i=k := by native_decide

theorem cut_ext_constant {T R : Int} (hT : (2^120:Int)≤T) (hR : R=512*T) :
    0<R ∧ 768*R≤(2^19)*R ∧ 0<(6144*(2^29)*R) ∧ (6144*(2^29)*R)≤T*(2^51) ∧
      256<T*T := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  exact Int.lt_of_lt_of_le (by decide : (256:Int)<(2^120)*(2^120))
    (Int.mul_self_le_mul_self (by decide) hT)

/-- A single common precomputed lock/crossing template extends each of
    its four true old ports along its own cardinal ray to arbitrary
    selected exterior ray cells. All new arms have >4-edge pairwise
    separation, including their original annular portions. -/
theorem extended_cut_bundle (lock : Bool) {T R : Int} (hT : (2^120:Int)≤T)
    (hRT : R=512*T) (hR : lowR stages=R) :
    ∃ ks : Fin 4→Nat,∃ xs : Fin 4→List Vec,
      (∀ i,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter (ks i))) (xs i)) ∧
      (∀ i,∀ u∈xs i,Future u ∧ dot u u=Phi.one ∧ closeSq (768*R) unitK u) ∧
      ∀ ns : Fin 4→Nat,
      (∀ i,¬closeSq ((2^19)*R) unitK (shift (cardFrame (cutSector lock i)) (eastCenter (ns i))))→
      (∀ i,closeSq (6144*(2^29)*R) unitK (shift (cardFrame (cutSector lock i)) (eastCenter (ns i))))→
      ∃ ys : Fin 4→List Vec,
      (∀ i,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter (ns i))) (ys i)) ∧
      (∀ i,∀ u∈ys i,Future u ∧ dot u u=Phi.one) ∧
      (∀ i k : Fin 4,i≠k→∀ u∈ys i,∀ v∈ys k,¬closeSq 256 u v) := by
  classical
  have hR' : lowR stages=512*T := hR.trans hRT
  have hT' : 1≤T := by omega
  obtain ⟨ks,xs,hr,hgap,hbound,hfar,hold,hguard⟩:=complete_arm_sharp_bundle lock hT' hR'
  have hbounds : ∀ i,∀ u∈xs i,Future u ∧ dot u u=Phi.one ∧ closeSq (768*R) unitK u := by
    intro i u hu
    have h:=hbound i u hu
    rwa [hR] at h
  refine ⟨ks,xs,hr,hbounds,?_⟩
  intro ns hnewFar hnewNear
  obtain ⟨hRpos,hRA,hU,hTM,hTT⟩:=cut_ext_constant hT hRT
  let endCell (i : Fin 4):=shift (cardFrame (cutSector lock i)) (eastCenter (ks i))
  have endMem (i : Fin 4) : endCell i∈xs i := endpoint_mem (hr i)
  have hEnds (i : Fin 4) := hbounds i _ (endMem i)
  have hgap' : ∀ i k : Fin 4,i≠k→∀ u∈xs i,∀ v∈xs k,¬closeSq (2^60) u v := by
    intro i k hik u hu v hv hc
    by_cases h : i<k
    · exact hgap i k h u hu v hv hc
    · have hk : k<i:=by omega
      exact hgap k i hk v hv u hu (close_symm hc)
  have hExist (i : Fin 4) := local_ray_continue_exact (s:=cutSector lock i) (i:=ks i) (j:=ns i)
    (T:=T) (U:=6144*(2^29)*R) (M:=2^51) (A:=(2^19)*R) (R:=768*R)
    (by omega) hU (by decide) (by omega) hRA hTM (hfar i) (hEnds i).2.2 (hnewFar i) (hnewNear i)
  let zs : Fin 4→List Vec := fun i=>Classical.choose (hExist i)
  have hspec (i : Fin 4) := Classical.choose_spec (hExist i)
  let ys : Fin 4→List Vec := fun i=>HyperbolicBugma.AnnulusStageList.splice (xs i) (zs i)
  have hSplice (i : Fin 4) := HyperbolicBugma.AnnulusStageList.splice_route (hr i) (hspec i).1
  refine ⟨ys,fun i=>(hSplice i).1,?_,?_⟩
  · intro i u hu
    rcases (hSplice i).2.2 u hu with h|h
    · exact ⟨(hbounds i u h).1,(hbounds i u h).2.1⟩
    · exact ⟨((hspec i).2 u h).2.1,((hspec i).2 u h).1⟩
  · intro i k hik u hu v hv
    have hI := (hSplice i).2.2 u hu
    have hK := (hSplice k).2.2 v hv
    rcases hI with hi|hi <;> rcases hK with hk|hk
    · intro hc
      exact hgap' i k hik u hi v hk (close_mono (hbounds i u hi).1 (hbounds k v hk).1 (by decide) (by decide) hc)
    · obtain ⟨_,hvF,hclose,_,_⟩:=(hspec k).2 v hk
      intro hc
      exact extension_away_from_foreign_arm (hEnds k).1 hvF (hbounds i u hi).1 (by decide) (by decide)
        (by decide) hclose (hgap' k i (Ne.symm hik) _ (endMem k) u hi) (close_symm hc)
    · obtain ⟨_,huF,hclose,_,_⟩:=(hspec i).2 u hi
      exact extension_away_from_foreign_arm (hEnds i).1 huF (hbounds k v hk).1 (by decide) (by decide)
        (by decide) hclose (hgap' i k hik _ (endMem i) v hk)
    · obtain ⟨_,_,_,huf,n,rfl⟩:=(hspec i).2 u hi
      obtain ⟨_,_,_,hvf,m,rfl⟩:=(hspec k).2 v hk
      exact different_cardinal_far (fun h=>hik (cut_sector_injective lock i k h)) (by omega) (by decide) hTT huf hvf

end HyperbolicBugma.CutExtendedArms
