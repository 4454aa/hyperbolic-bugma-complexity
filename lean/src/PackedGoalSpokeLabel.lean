import PackedGoalFarFinish
import PackedGoalLookup
namespace HyperbolicBugma.PackedGoalSpokeLabel
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.StripStockCore HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedCutLabels HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.CutArmRay
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

attribute [local irreducible] packedAtlas siteRole socketSite sites cutTags siteTags plainTags


open HyperbolicBugma.PackedTerminalLabel HyperbolicBugma.PackedGoalLabel HyperbolicBugma.GoalSiteFacts

open HyperbolicBugma.PackedGoalFarRay HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.HaloFrameAtlas
attribute [local irreducible] centerFrame emptySpoke haloFrames
theorem goal_plain_record_find {S:GridScale} (G:GridFamily S)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {v:Vec}
    (Htag:(v,loc B .goal)∈plainTags G hI B (socketSite B .goal)):
    (labelRecords G hI B).find? (fun r=>r.1==v)=some (v,loc B .goal):=by
  let p:=socketSite B .goal
  have hm:=goal_site_mem hI B
  have hr:=goal_site_plain hI B
  have hbox:BoxTube S p.1 p.2 v:=plain_tag_box G hI B p Htag
  have hcut:(((sites hI B).flatMap (fun t=>match siteRole hI B t with
      | .lock=>cutTags (S:=S) hI B t true
      | .cross=>cutTags (S:=S) hI B t false
      | .plain=>[]))).find? (fun r=>r.1==v)=none:=by
    apply List.find?_eq_none.mpr
    intro r hh heq
    obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp hh
    obtain ⟨x,z⟩:=r
    have hx:x=v:=beq_iff_eq.mp heq
    subst x
    by_cases hpt:p=t
    · subst t
      rw [show siteRole hI B p=.plain from hr] at ht
      exact List.not_mem_nil ht
    · cases hrole:siteRole hI B t
      · rw [hrole] at ht
        exact (distinct_box_no_contact hpt hbox (cut_tag_box hI B t true ht)).1 rfl
      · rw [hrole] at ht
        exact (distinct_box_no_contact hpt hbox (cut_tag_box hI B t false ht)).1 rfl
      · rw [hrole] at ht
        exact List.not_mem_nil ht
  have hsites:((sites hI B).flatMap (siteTags G hI B)).find? (fun r=>r.1==v)=some (v,loc B .goal):=by
    apply find_flat_unique _ _ _ (a:=p) hm
    · unfold siteTags
      rw [show siteRole hI B p=.plain from hr]
      have hExist:∃ r,(plainTags G hI B p).find? (fun r=>r.1==v)=some r:=by
        cases hfind:(plainTags G hI B p).find? (fun r=>r.1==v) with
        | none=>exact False.elim (List.find?_eq_none.mp hfind _ Htag (by simp))
        | some r=>exact ⟨r,rfl⟩
      obtain ⟨r,hfind⟩:=hExist
      obtain ⟨x,z⟩:=r
      have hh : (((x,z):VecRecord).1==v) = true := List.find?_some (p:=fun r:VecRecord=>r.1==v) hfind
      have hx:x=v:=beq_iff_eq.mp hh
      have hz:z=loc B .goal:=goal_plain_tags_all G hI B (List.mem_of_find?_eq_some hfind)
      rwa [hx,hz] at hfind
    · intro t ht htp
      apply List.find?_eq_none.mpr
      intro r hh heq
      obtain ⟨x,z⟩:=r
      have hx:x=v:=beq_iff_eq.mp heq
      subst x
      exact (distinct_box_no_contact (Ne.symm htp) hbox (site_tag_box G hI B t hh)).1 rfl
  change (labelRecords G hI B).find? (fun r=>r.1==v)=some (v,loc B .goal)
  have Hrec:labelRecords G hI B=
    ((sites hI B).flatMap (fun t=>match siteRole hI B t with
      | .lock=>cutTags (S:=S) hI B t true
      | .cross=>cutTags (S:=S) hI B t false
      | .plain=>[]))++((sites hI B).flatMap (siteTags G hI B))++
      (allEdges hI B).flatMap (fun e=>tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire))) := by
    unfold labelRecords
    congr 2
  rw [Hrec,List.find?_append,List.find?_append,hcut,hsites]
  rfl

theorem goal_spoke_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} (hx:x∈emptySpoke (G.horiz (socketSite B .goal).2) 1):
    (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x,loc B .goal)
      ∈plainTags G hI B (socketSite B .goal):=by
  have hV:=empty_spoke_cell (G.horiz (socketSite B .goal).2) 1 hx
  have hc:=center_frame_spec ⟨hV.1,hV.2.1⟩
  have hmem:x∈(haloFrames (centerFrame x)).map Frame.c0:=by have hh:=halo_center_mem (centerFrame x); rw [hc.2] at hh; exact hh
  obtain ⟨D,hD,hEq⟩:=List.mem_map.mp hmem
  unfold plainTags
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨1,goal_active hI B,?_⟩
  rw [goal_side_label hI B]
  apply List.mem_map.mpr
  refine ⟨D,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨x,hx,hD⟩
  · exact congrArg (fun q=>(shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) q,loc B .goal)) hEq

theorem goal_spoke_nodeAt {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} (hx:x∈emptySpoke (G.horiz (socketSite B .goal).2) 1)
    {q h:Nat}
    (hq:q<(packedAtlas G hI B).size)
    (he:(packedAtlas G hI B)[q]!.c0=shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x):
    nodeAt G hI B q h=some (loc B .goal):=by
  unfold nodeAt
  rw [if_pos hq,he,goal_plain_record_find G hI B (goal_spoke_tag G hI B hx)]
  rfl

end HyperbolicBugma.PackedGoalSpokeLabel
