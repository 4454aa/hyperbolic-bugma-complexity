import PackedNativeCover
import PackedSameSiteGap
namespace HyperbolicBugma.PackedPrefixSeparation
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedRouteGap HyperbolicBugma.TailData
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmRay HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualArmTransport HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FieldMetric
open HyperbolicBugma.LorentzCone HyperbolicBugma.SampleMargins HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GuardGeometry
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.StrongOriginGuard
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.ActualRouteFrames
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

def outerFrames (lock : Bool) (i : Fin 4) : List Frame :=(allPrefixFrames lock i).drop 19

def contactCheck (F : Frame) (ss : Std.HashSet Vec) : Bool :=
  !ss.contains F.c0 && (List.range 4).all (fun d=> !ss.contains (nextFrame F d).c0)

def pairCheck (lock : Bool) (i k : Fin 4) : Bool :=
  let ss:=centersSet (nativePrefixCenters lock k)
  (outerFrames lock i).all (fun F=>contactCheck F ss)

def coreCheck (lock : Bool) (i : Fin 4) : Bool :=
  let ss:=centersSet (coreLocal lock)
  (outerFrames lock i).all (fun F=>contactCheck F ss)

theorem prefix_pair_checked : ∀ lock : Bool,∀ i k : Fin 4,i≠k→pairCheck lock i k=true := by native_decide
theorem prefix_core_checked : ∀ lock : Bool,∀ i : Fin 4,coreCheck lock i=true := by native_decide

theorem contact_check_spec {F : Frame} (hF : frameValid F) {vs : List Vec}
    (h : contactCheck F (centersSet vs)=true) {v : Vec} (hv:v∈vs) : F.c0≠v ∧ ¬originalEdge F.c0 v := by
  have hv':(centersSet vs).contains v=true:=by rw [centersSet_contains,List.contains_iff_mem]; exact hv
  simp only [contactCheck,Bool.and_eq_true,Bool.not_eq_true] at h
  constructor
  · intro he
    rw [he,hv'] at h
    simp at h
  · intro he
    obtain ⟨d,hd⟩:=next_frame_exists F hF.1 he
    have hh:=List.all_eq_true.mp h.2 d.val (List.mem_range.mpr d.isLt)
    rw [hd,hv'] at hh
    contradiction

theorem outer_valid {lock : Bool} {i : Fin 4} {F : Frame} (hF:F∈outerFrames lock i) : frameValid F := by
  have hf: F∈allPrefixFrames lock i:=List.mem_of_mem_drop hF
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
  exact prefix_frame_valid lock i (List.mem_range.mp hj)

theorem different_prefix_no_contact {lock : Bool} {i k : Fin 4} (hd:i≠k)
    {F : Frame} (hF:F∈outerFrames lock i) {v : Vec} (hv:v∈nativePrefixCenters lock k) :
    F.c0≠v∧¬originalEdge F.c0 v :=
  contact_check_spec (outer_valid hF) (List.all_eq_true.mp (prefix_pair_checked lock i k hd) F hF) hv

theorem prefix_core_no_contact {lock : Bool} {i : Fin 4} {F : Frame}
    (hF:F∈outerFrames lock i) {v : Vec} (hv:v∈coreLocal lock) :
    F.c0≠v∧¬originalEdge F.c0 v :=
  contact_check_spec (outer_valid hF) (List.all_eq_true.mp (prefix_core_checked lock i) F hF) hv


def earlyCheck (lock : Bool) (i : Fin 4) : Bool :=
  let ss:=centersSet ((nativePrefixCenters lock i).take 18)
  (outerFrames lock i).all (fun F=>contactCheck F ss)

theorem prefix_early_checked : ∀ lock : Bool,∀ i : Fin 4,earlyCheck lock i=true := by native_decide

theorem prefix_early_no_contact {lock : Bool} {i : Fin 4} {F : Frame}
    (hF:F∈outerFrames lock i) {v : Vec} (hv:v∈(nativePrefixCenters lock i).take 18) :
    F.c0≠v∧¬originalEdge F.c0 v :=
  contact_check_spec (outer_valid hF) (List.all_eq_true.mp (prefix_early_checked lock i) F hF) hv


def prefixQueryCheck (lock : Bool) (i : Fin 4) : Bool :=
  let qs:=nativeQuerySet lock
  ((nativePrefixCenters lock i).take 19).all (fun v=>qs.contains v)

theorem prefix_query_checked : ∀ lock : Bool,∀ i : Fin 4,prefixQueryCheck lock i=true := by native_decide

theorem prefix_early_query {lock : Bool} {i : Fin 4} {v : Vec} (hv:v∈(nativePrefixCenters lock i).take 19) :
    queryLocal lock v := by
  have h:=List.all_eq_true.mp (prefix_query_checked lock i) v hv
  unfold nativeQuerySet at h
  rw [centersSet_contains,List.contains_iff_mem] at h
  cases lock
  · exact h
  · change lockQ19 v
    unfold lockQ19
    simpa only [if_true] using h

end HyperbolicBugma.PackedPrefixSeparation
