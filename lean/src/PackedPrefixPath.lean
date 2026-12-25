import PackedActiveTagContact
namespace HyperbolicBugma.PackedPrefixPath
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
open HyperbolicBugma.PackedActiveContactAudit HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone
open HyperbolicBugma.ActualArmTransport HyperbolicBugma.FermiGridSeparation HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.PackedWideAt
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
attribute [local irreducible] sites allEdges packedAtlas labelRecords siteTags lockFrames crossFrames

theorem prefix_center_in_atlas {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) {lock : Bool}
    (hr:siteRole hI B p=roleOf lock) (i : Fin 4) {j : Nat} (hj:j<(cutPrefix lock i).length) :
    shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j).c0∈(packedAtlas G hI B).toList.map Frame.c0 := by
  unfold packedAtlas
  apply priority_centers.mpr
  right
  apply List.mem_map.mpr
  refine ⟨compose (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j),?_,rfl⟩
  simp only [List.flatten_append,List.mem_append]
  left;left
  apply List.mem_flatten.mpr
  refine ⟨install S p (prefixLocal (siteRole hI B p)),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  apply List.mem_map.mpr
  refine ⟨prefixFrame lock i j,?_,rfl⟩
  rw [hr,prefix_role]
  exact List.mem_flatMap.mpr ⟨i,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) i,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

theorem prefix_index_exists {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) {lock : Bool}
    (hr:siteRole hI B p=roleOf lock) (i : Fin 4) {j : Nat} (hj:j<(cutPrefix lock i).length) :
    ∃ q<(packedAtlas G hI B).size,
      (packedAtlas G hI B)[q]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j).c0 := by
  obtain ⟨F,hF,hc⟩:=List.mem_map.mp (prefix_center_in_atlas G hI B hp hr i hj)
  obtain ⟨q,hq,he⟩:=Array.mem_iff_getElem.mp (Array.mem_toList.mp hF)
  refine ⟨q,hq,?_⟩
  rw [getElem!_pos (packedAtlas G hI B) q hq,he]
  exact hc

theorem prefix_edge {lock : Bool} (i : Fin 4) {j : Nat} (hj:j<(cutPrefix lock i).length) :
    originalEdge (prefixFrame lock i j).c0 (prefixFrame lock i (j+1)).c0 := by
  rw [prefix_frame_succ]
  exact move_edge _ (prefix_frame_valid lock i hj) (2:Fin 4)

theorem prefix_world_edge (S : GridScale) (p : Point) {lock : Bool} (i : Fin 4) {j : Nat}
    (hj:j<(cutPrefix lock i).length) :
    originalEdge (shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j).c0)
      (shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i (j+1)).c0) :=
  shift_edge _ (macro_valid p.1 (S.row p.2)).1 (macro_valid p.1 (S.row p.2)).2.2 (prefix_edge i hj)

theorem prefix_outer_end_wide {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) {lock : Bool}
    (hr:siteRole hI B p=roleOf lock) (i : Fin 4) :
    ∃ q<(packedAtlas G hI B).size,
      (packedAtlas G hI B)[q]!.c0=
        shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i ((cutPrefix lock i).length-1)).c0 ∧
      HyperbolicBugma.FullBallManeuvers.WideAt (packedAtlas G hI B) q := by
  rw [prefix_end_center]
  apply packed_arm_wide G hI B hp hr i
  exact HyperbolicBugma.FermiHalfspaceRoute.route_head_mem ((G.device p.2 lock).route i)

end HyperbolicBugma.PackedPrefixPath
