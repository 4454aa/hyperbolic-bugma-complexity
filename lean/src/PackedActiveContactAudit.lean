import PackedOpenCover
namespace HyperbolicBugma.PackedActiveContactAudit
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedLockRegions HyperbolicBugma.IncidentLabels
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.PackedTemplateBounds HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.PackedOpenClassification HyperbolicBugma.PackedOpenCover HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.WideHaloSeparation HyperbolicBugma.PackedEdgeQuery
set_option maxHeartbeats 100000
set_option maxRecDepth 10000

def prefixActiveContactCheck (lock : Bool) (i : Fin 4) : Bool :=
  let ss:=centersSet (activeCenters lock)
  (outerFrames lock i).all fun F=>
    !ss.contains F.c0 && (List.range 4).all fun d=>
      let v:=(nextFrame F d).c0
      !ss.contains v || ((F.c0==(prefixFrame lock i 19).c0) && (v==(prefixFrame lock i 18).c0))

theorem prefix_active_contact_checked : ∀ lock : Bool,∀ i : Fin 4,prefixActiveContactCheck lock i=true := by native_decide

theorem active_center_mem {lock : Bool} {q : Nat} (hq:activeR19 lock q=true) :
    (sourceFrames lock)[q]!.c0∈activeCenters lock :=
  List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨List.mem_range.mpr (active_in hq),hq⟩,rfl⟩

theorem prefix_active_contact {lock : Bool} {i : Fin 4} {F : Frame} (hf:F∈outerFrames lock i)
    {q : Vec} (hq:q∈activeCenters lock) (hc:Contact F.c0 q) :
    F.c0=(prefixFrame lock i 19).c0 ∧ q=(prefixFrame lock i 18).c0 := by
  have H:=prefix_active_contact_checked lock i
  unfold prefixActiveContactCheck at H
  have h:=List.all_eq_true.mp H F hf
  have hmem:(centersSet (activeCenters lock)).contains q=true:=by
    rw [centersSet_contains,List.contains_iff_mem]; exact hq
  simp only [Bool.and_eq_true,Bool.not_eq_true] at h
  rcases hc with hEq|hE
  · rw [hEq,hmem] at h; simp at h
  · obtain ⟨d,hd⟩:=next_frame_exists F (outer_valid hf).1 hE
    have hh:=List.all_eq_true.mp h.2 d.val (List.mem_range.mpr d.isLt)
    rw [hd,hmem] at hh
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hh
    exact hh

def cutActiveContactCheck (lock : Bool) (i : Fin 4) : Bool :=
  let ss:=centersSet (activeCenters lock)
  let F:=cutLocal lock i
  let j:=cutIndex lock i
  (List.range 4).all fun d=>
    let v:=(nextFrame F d).c0
    !ss.contains v || (v==(prefixFrame lock j 15).c0) || (v==(prefixFrame lock j 17).c0)

theorem cut_active_contact_checked : ∀ lock : Bool,∀ i : Fin 4,cutActiveContactCheck lock i=true := by native_decide

theorem cut_active_contact {lock : Bool} {i : Fin 4} {q : Vec}
    (hq:q∈activeCenters lock) (hc:originalEdge (cutLocal lock i).c0 q) :
    q=(prefixFrame lock (cutIndex lock i) 15).c0∨q=(prefixFrame lock (cutIndex lock i) 17).c0 := by
  obtain ⟨d,hd⟩:=next_frame_exists (cutLocal lock i) (native_valid (cut_local_native lock i)).1 hc
  have H:=cut_active_contact_checked lock i
  unfold cutActiveContactCheck at H
  have h:=List.all_eq_true.mp H d.val (List.mem_range.mpr d.isLt)
  have hm:(centersSet (activeCenters lock)).contains q=true:=by
    rw [centersSet_contains,List.contains_iff_mem]; exact hq
  rw [hd] at h
  dsimp only at h
  rw [hm] at h
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at h
  exact h

end HyperbolicBugma.PackedActiveContactAudit
