import PackedTerminalLabel
namespace HyperbolicBugma.PackedTerminalLabelFullFast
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


open HyperbolicBugma.PackedTerminalLabel

theorem terminal_record_find {S:GridScale} (G:GridFamily S)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:Socket} (hs:s.valid I) (hm:socketSite B s∈sites hI B)
    (hr:siteRole hI B (socketSite B s)=.plain) :
    let v:=(chartFrame S (socketSite B s) (nextFrame origin (cutSector true (localSide s)).val)).c0
    (labelRecords G hI B).find? (fun r=>r.1==v)=some (v,loc B s):=by
  dsimp only
  let p:=socketSite B s
  let d:=cutSector true (localSide s)
  let v:=(chartFrame S p (nextFrame origin d.val)).c0
  have hbox:BoxTube S p.1 p.2 v:=small_box (terminal_small d)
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
  have hsites:((sites hI B).flatMap (siteTags G hI B)).find? (fun r=>r.1==v)=some (v,loc B s):=by
    apply find_flat_unique _ _ _ (a:=p) hm
    · unfold siteTags
      rw [show siteRole hI B p=.plain from hr]
      exact plain_terminal_find G hI B hs
    · intro t ht htp
      apply List.find?_eq_none.mpr
      intro r hh heq
      obtain ⟨x,z⟩:=r
      have hx:x=v:=beq_iff_eq.mp heq
      subst x
      exact (distinct_box_no_contact (Ne.symm htp) hbox (site_tag_box G hI B t hh)).1 rfl
  change (labelRecords G hI B).find? (fun r=>r.1==v)=some (v,loc B s)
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

theorem terminal_nodeAt {S:GridScale} (G:GridFamily S)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:Socket} (hs:s.valid I) (hm:socketSite B s∈sites hI B)
    (hr:siteRole hI B (socketSite B s)=.plain)
    {q h:Nat} (hq:q<(packedAtlas G hI B).size)
    (he:(packedAtlas G hI B)[q]!.c0=(chartFrame S (socketSite B s) (nextFrame origin (cutSector true (localSide s)).val)).c0):
    nodeAt G hI B q h=some (loc B s):=by
  unfold nodeAt
  rw [if_pos hq,he,terminal_record_find G hI B hs hm hr]
  rfl

end HyperbolicBugma.PackedTerminalLabelFullFast
