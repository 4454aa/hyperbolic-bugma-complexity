import PackedProtectedEmbed
namespace HyperbolicBugma.PackedWideAt
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.FermiQueryFamily HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedEdgeQuery HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.SweepBound HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiTemplateWindow (xTranslate)
open HyperbolicBugma.GridDirectedEdges
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

theorem ball_rotate_checked :
    ∀ j : Fin 4,ball3.all (fun H=>(ball3.map Frame.c0).contains (shift (rotationFrame j) H.c0))=true := by native_decide

theorem ball_rotate (j : Fin 4) {H : Frame} (hh : H∈ball3) :
    ∃ K∈ball3,K.c0=shift (rotationFrame j) H.c0 :=
    List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp (ball_rotate_checked j) H hh))

theorem origin_in_ball : origin∈ball3 := by native_decide

theorem halo_center_mem (F : Frame) : F.c0∈(haloFrames F).map Frame.c0 := by
  exact List.mem_map.mpr ⟨compose F origin,List.mem_map.mpr ⟨origin,origin_in_ball,rfl⟩,congrArg Frame.c0 (compose_unit_right F)⟩

theorem wide_of_halo {ts : Array Frame} {F : Frame} (hF : frameValid F)
    (hmem : ∀ v∈(haloFrames F).map Frame.c0,v∈ts.toList.map Frame.c0)
    (hvalid : ∀ H∈ts.toList,frameValid H) :
    ∃ p<ts.size,ts[p]!.c0=F.c0 ∧ WideAt ts p := by
  obtain ⟨H,hH,hc⟩:=List.mem_map.mp (hmem _ (halo_center_mem F))
  obtain ⟨p,hp,he⟩:=Array.mem_iff_getElem.mp (Array.mem_toList.mp hH)
  have hp' : ts[p]! = H:=by rw [getElem!_pos ts p hp]; exact he
  have hP:=hvalid H hH
  obtain ⟨j,hj⟩:=same_center_rotation F H hF.1 hP.1 hc.symm hF.2.1 hP.2.1
  refine ⟨p,hp,by rw [hp',hc],hp,?_⟩
  intro K hk
  obtain ⟨D,hD,hDe⟩:=ball_rotate j hk
  apply hmem
  refine List.mem_map.mpr ⟨compose F D,List.mem_map.mpr ⟨D,hD,rfl⟩,?_⟩
  rw [hp']
  -- same_center_rotation gives H = compose F rotation, or converse.
  rw [hj]
  change shift F D.c0=shift (compose F (rotationFrame j)) K.c0
  rw [←shift_compose,hDe]


/-- Each chosen local route center has an entire halo in the global
priority atlas, even if some frame gauges were replaced by earlier charts. -/
theorem installed_widen_ball {vs : List Vec} {v : Vec} (hv : v∈vs)
    (F : Frame) {D : Frame} (hd : D∈haloFrames (compose F (centerFrame v))) :
    D∈(widen vs).map (compose F) := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp hd
  rw [compose_assoc]
  exact List.mem_map.mpr ⟨compose (centerFrame v) H,
    List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨H,hH,rfl⟩⟩,rfl⟩

theorem installed_widen_is_wide {ts : Array Frame} {vs : List Vec} {v : Vec} (hv : v∈vs)
    (hV : Future v ∧ dot v v=Phi.one) {F : Frame} (hF : frameValid F)
    (hmem : ∀ D∈(widen vs).map (compose F),D.c0∈ts.toList.map Frame.c0)
    (hvalid : ∀ D∈ts.toList,frameValid D) :
    ∃ p<ts.size,ts[p]!.c0=shift F v ∧ WideAt ts p := by
  have hV':=center_frame_spec hV
  obtain ⟨p,hp,he,hw⟩:=wide_of_halo (compose_valid hF hV'.1)
    (fun z hz=>by obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hz; exact hmem D (installed_widen_ball hv F hD)) hvalid
  change ts[p]!.c0=shift F (centerFrame v).c0 at he
  rw [hV'.2] at he
  exact ⟨p,hp,he,hw⟩

theorem packed_arm_wide {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp : p∈sites hI B)
    {lock : Bool} (hr : siteRole hI B p=PackedQueryExact.roleOf lock)
    (i : Fin 4) {v : Vec} (hv : v∈(G.device p.2 lock).arms i) :
    ∃ s<(packedAtlas G hI B).size,
      (packedAtlas G hI B)[s]!.c0=shift (macroFrame p.1 (S.row p.2)) v ∧ WideAt (packedAtlas G hI B) s := by
  let vs:=(List.finRange 4).flatMap (G.device p.2 lock).arms
  have hv':v∈vs:=List.mem_flatMap.mpr ⟨i,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) i,hv⟩
  have hV:Future v∧dot v v=Phi.one:=⟨((G.device p.2 lock).armBound i v hv).1,((G.device p.2 lock).armBound i v hv).2.1⟩
  apply installed_widen_is_wide hv' hV (macro_valid _ _) _ (fun _ h=>packed_frame_valid G hI B h)
  intro D hD
  apply priority_centers.mpr
  right
  apply List.mem_map.mpr
  refine ⟨D,?_,rfl⟩
  simp only [List.flatten_append,List.mem_append]
  left; right
  apply List.mem_flatten.mpr
  refine ⟨install S p (armLocal G p (siteRole hI B p) (activeSides hI B p)),?_,?_⟩
  · exact List.mem_map.mpr ⟨p,hp,rfl⟩
  · unfold install
    rwa [hr,PackedQueryExact.arm_role]

theorem packed_blank_wide {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp : p∈sites hI B)
    (hr : siteRole hI B p=.plain) {i : Fin 4} (hi : i∈activeSides hI B p)
    {v : Vec} (hv : v∈emptySpoke (G.horiz p.2) i) :
    ∃ s<(packedAtlas G hI B).size,
      (packedAtlas G hI B)[s]!.c0=shift (macroFrame p.1 (S.row p.2)) v ∧ WideAt (packedAtlas G hI B) s := by
  let vs:=(activeSides hI B p).flatMap (emptySpoke (G.horiz p.2))
  have hv':v∈vs:=List.mem_flatMap.mpr ⟨i,hi,hv⟩
  have hV:Future v∧dot v v=Phi.one:=⟨(empty_spoke_cell (G.horiz p.2) i hv).1,(empty_spoke_cell (G.horiz p.2) i hv).2.1⟩
  apply installed_widen_is_wide hv' hV (macro_valid _ _) _ (fun _ h=>packed_frame_valid G hI B h)
  intro D hD
  apply priority_centers.mpr
  right
  apply List.mem_map.mpr
  refine ⟨D,?_,rfl⟩
  simp only [List.flatten_append,List.mem_append]
  left; right
  apply List.mem_flatten.mpr
  refine ⟨install S p (armLocal G p (siteRole hI B p) (activeSides hI B p)),?_,?_⟩
  · exact List.mem_map.mpr ⟨p,hp,rfl⟩
  · unfold install
    rwa [hr,armLocal]


theorem packed_edge_wide {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {e : OwnedEdge B} (he : e∈allEdges hI B)
    {v : Vec} (hv : v∈linkedCells G e.src e.dst) :
    ∃ s<(packedAtlas G hI B).size,
      (packedAtlas G hI B)[s]!.c0=v ∧ WideAt (packedAtlas G hI B) s := by
  have hmem : ∀ D∈edgeLocal G e.src e.dst,D.c0∈(packedAtlas G hI B).toList.map Frame.c0 := by
    intro D hd
    apply priority_centers.mpr
    right
    apply List.mem_map.mpr
    refine ⟨D,?_,rfl⟩
    simp only [List.flatten_append,List.mem_append]
    right
    exact List.mem_flatten.mpr ⟨edgeLocal G e.src e.dst,List.mem_map.mpr ⟨e,he,rfl⟩,hd⟩
  unfold linkedCells at hv
  unfold edgeLocal at hmem
  split at hv
  · have h : e.dst.1=e.src.1+1:=by assumption
    rw [if_pos h] at hmem
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
    rw [←east_frame_action_all]
    exact installed_widen_is_wide hu ((G.horiz e.src.2).cellActual _ hu) (east_frame_valid _) hmem
      (fun _ h=>packed_frame_valid G hI B h)
  · have h : ¬e.dst.1=e.src.1+1:=by assumption
    rw [if_neg h] at hmem
    split at hv
    · have he' : e.dst.2=e.src.2+1:=by assumption
      rw [if_pos he'] at hmem
      change v∈verticalList e.src.1 (S.row e.src.2+S.V) (S.step-2*S.V) at hv
      rw [vertical_template] at hv
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
      rw [←east_frame_action_all]
      exact installed_widen_is_wide hu (vertical_actual _ _ _ hu) (east_frame_valid _) hmem
        (fun _ h=>packed_frame_valid G hI B h)
    · have he' : ¬e.dst.2=e.src.2+1:=by assumption
      rw [if_neg he'] at hmem
      split at hv
      · have he'' : e.src.1=e.dst.1+1:=by assumption
        rw [if_pos he''] at hmem
        rw [List.mem_reverse] at hv
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
        rw [←east_frame_action_all]
        exact installed_widen_is_wide hu ((G.horiz e.dst.2).cellActual _ hu) (east_frame_valid _) hmem
          (fun _ h=>packed_frame_valid G hI B h)
      · have he'' : ¬e.src.1=e.dst.1+1:=by assumption
        rw [if_neg he''] at hmem
        rw [List.mem_reverse] at hv
        change v∈verticalList e.dst.1 (S.row e.dst.2+S.V) (S.step-2*S.V) at hv
        rw [vertical_template] at hv
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
        rw [←east_frame_action_all]
        exact installed_widen_is_wide hu (vertical_actual _ _ _ hu) (east_frame_valid _) hmem
          (fun _ h=>packed_frame_valid G hI B h)

end HyperbolicBugma.PackedWideAt
