import ActualPackedAtlas
namespace HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.ComputedEdges
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem native_checked : ∀ lock : Bool,(nativeFrames lock).all frameCheck=true := by native_decide

theorem native_valid {lock : Bool} {F : Frame} (h : F∈nativeFrames lock) : frameValid F := by
  have hv:=List.all_eq_true.mp (native_checked lock) F h
  simp only [frameCheck,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact ⟨hv.1.1,hv.1.2,hv.2⟩

theorem nativeLocal_valid {r : SiteRole} {F : Frame} (h : F∈nativeLocal r) : frameValid F := by
  cases r
  · exact native_valid h
  · exact native_valid h
  · simp [nativeLocal] at h

theorem prefix_valid {lock : Bool} {F : Frame} (h : F∈(List.finRange 4).flatMap (allPrefixFrames lock)) :
    frameValid F := by
  obtain ⟨i,_,hF⟩:=List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hF
  exact prefix_frame_valid lock i (List.mem_range.mp hj)

theorem prefixLocal_valid {r : SiteRole} {F : Frame} (h : F∈prefixLocal r) : frameValid F := by
  cases r
  · exact prefix_valid h
  · exact prefix_valid h
  · simp [prefixLocal] at h

theorem armLocal_valid {S : GridScale} (G : GridFamily S) (p : Point)
    (r : SiteRole) (ds : List (Fin 4)) {F : Frame} (h : F∈armLocal G p r ds) : frameValid F := by
  cases r
  · apply widen_valid _ F h
    intro v hv
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
    exact ⟨((G.device p.2 true).armBound i v hi).1, ((G.device p.2 true).armBound i v hi).2.1⟩
  · apply widen_valid _ F h
    intro v hv
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
    exact ⟨((G.device p.2 false).armBound i v hi).1, ((G.device p.2 false).armBound i v hi).2.1⟩
  · apply widen_valid _ F h
    intro v hv
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
    exact ⟨(empty_spoke_cell (G.horiz p.2) i hi).1,(empty_spoke_cell (G.horiz p.2) i hi).2.1⟩

theorem vertical_actual (i j n : Nat) {v : Vec} (hv : v∈verticalList i j n) :
    Future v ∧ dot v v=Phi.one := by
  induction n generalizing j with
  | zero=>
    simp [verticalList] at hv
    subst v
    exact ⟨(anchor_actual i j).2,(anchor_actual i j).1⟩
  | succ n ih=>
    simp only [verticalList,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact ⟨(anchor_actual i j).2,(anchor_actual i j).1⟩
    · exact ih _ hv

theorem edgeLocal_valid {S : GridScale} (G : GridFamily S) (p q : Point)
    {F : Frame} (h : F∈edgeLocal G p q) : frameValid F := by
  unfold edgeLocal at h
  split at h
  · obtain ⟨D,hd,rfl⟩:=List.mem_map.mp h
    exact compose_valid (east_frame_valid p.1) (widen_valid (G.horiz p.2).cellActual D hd)
  · split at h
    · obtain ⟨D,hd,rfl⟩:=List.mem_map.mp h
      exact compose_valid (east_frame_valid p.1) (widen_valid (fun v hv=>vertical_actual _ _ _ hv) D hd)
    · split at h
      · obtain ⟨D,hd,rfl⟩:=List.mem_map.mp h
        exact compose_valid (east_frame_valid q.1) (widen_valid (G.horiz q.2).cellActual D hd)
      · obtain ⟨D,hd,rfl⟩:=List.mem_map.mp h
        exact compose_valid (east_frame_valid q.1) (widen_valid (fun v hv=>vertical_actual _ _ _ hv) D hd)

theorem installed_valid {S : GridScale} {p : Point} {fs : List Frame}
    (hfs : ∀ F∈fs,frameValid F) {F : Frame} (hF : F∈install S p fs) : frameValid F := by
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hF
  exact compose_valid (macro_valid p.1 (S.row p.2)) (hfs D hd)

theorem packed_frame_valid {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {F : Frame} (hf : F∈(packedAtlas G hI B).toList) :
    frameValid F := by
  have h:=priority_subset hf
  rcases h with ha|he
  · obtain ⟨p,_,hp⟩:=List.mem_flatMap.mp ha
    exact installed_valid (fun _ h=>nativeLocal_valid h) hp
  · simp only [List.flatten_append,List.mem_append] at he
    rcases he with (he|he)|he
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨p,_,rfl⟩:=List.mem_map.mp hfs
      exact installed_valid (fun _ h=>prefixLocal_valid h) hF
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨p,_,rfl⟩:=List.mem_map.mp hfs
      exact installed_valid (fun _ h=>armLocal_valid G p _ _ h) hF
    · obtain ⟨fs,hfs,hF⟩:=List.mem_flatten.mp he
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hfs
      exact edgeLocal_valid G e.src e.dst hF

end HyperbolicBugma.PackedAtlasValidity
