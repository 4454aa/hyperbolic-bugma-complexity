import PackedWideRouteData
namespace HyperbolicBugma.PackedEdgeRouteData
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.PackedWideAt HyperbolicBugma.PackedOpenCover HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.PackedLabels
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ActualIndexedWideRoute HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.LockedInventory HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.TaggedVacant HyperbolicBugma.PriorityAtlas HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.MetricDiscretization HyperbolicBugma.LongLock
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.LorentzCone HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.SampleMargins HyperbolicBugma.FermiVerticalRoute
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges

open HyperbolicBugma.GramInverse HyperbolicBugma.FermiStrip HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiTemplateWindow (xTranslate)
open HyperbolicBugma.PackedGoalGap HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.PackedStockVacancyGap
open HyperbolicBugma.MacroWireRoute
set_option maxHeartbeats 150000
attribute [local irreducible] edgeLocal

theorem widen_has_center' {xs:List Vec} {x:Vec} (hx:x∈xs) (hV:Future x∧dot x x=Phi.one):
    ∃ F∈widen xs,F.c0=x:=by
  obtain ⟨F,hF,hc⟩:=List.mem_map.mp (halo_center_mem (centerFrame x))
  exact ⟨F,List.mem_flatMap.mpr ⟨x,hx,hF⟩,hc.trans (center_frame_spec hV).2⟩

theorem edge_center_local {S:GridScale} (G:GridFamily S) {p q:Point} {x:Vec}
    (hx:x∈linkedCells G p q): ∃ F∈edgeLocal G p q,F.c0=x:=by
  unfold linkedCells at hx
  unfold edgeLocal
  split at hx
  · rename_i H
    rw [if_pos H]
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    obtain ⟨F,hF,hc⟩:=widen_has_center' hu ((G.horiz p.2).cellActual _ hu)
    exact ⟨compose (eastFrame p.1) F,List.mem_map.mpr ⟨F,hF,rfl⟩,by change shift (eastFrame p.1) F.c0=xTranslate p.1 u;rw [hc,east_frame_action_all]⟩
  · rename_i H
    rw [if_neg H]
    split at hx
    · rename_i H'
      rw [if_pos H']
      change x∈verticalList p.1 (S.row p.2+S.V) (S.step-2*S.V) at hx
      rw [vertical_template] at hx
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      obtain ⟨F,hF,hc⟩:=widen_has_center' hu (vertical_actual _ _ _ hu)
      exact ⟨compose (eastFrame p.1) F,List.mem_map.mpr ⟨F,hF,rfl⟩,by change shift (eastFrame p.1) F.c0=xTranslate p.1 u;rw [hc,east_frame_action_all]⟩
    · rename_i H'
      rw [if_neg H']
      split at hx
      · rename_i H''
        rw [if_pos H'']
        rw [List.mem_reverse] at hx
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
        obtain ⟨F,hF,hc⟩:=widen_has_center' hu ((G.horiz q.2).cellActual _ hu)
        exact ⟨compose (eastFrame q.1) F,List.mem_map.mpr ⟨F,hF,rfl⟩,by change shift (eastFrame q.1) F.c0=xTranslate q.1 u;rw [hc,east_frame_action_all]⟩
      · rename_i H''
        rw [if_neg H'']
        rw [List.mem_reverse] at hx
        change x∈verticalList q.1 (S.row q.2+S.V) (S.step-2*S.V) at hx
        rw [vertical_template] at hx
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
        obtain ⟨F,hF,hc⟩:=widen_has_center' hu (vertical_actual _ _ _ hu)
        exact ⟨compose (eastFrame q.1) F,List.mem_map.mpr ⟨F,hF,rfl⟩,by change shift (eastFrame q.1) F.c0=xTranslate q.1 u;rw [hc,east_frame_action_all]⟩

theorem edge_center_record {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {E:OwnedEdge B} {x:Vec} (hx:x∈linkedCells G E.src E.dst):
    (x,wireLabel E.wire)∈tagFrames id (edgeLocal G E.src E.dst) (some (wireLabel E.wire)):=by
  obtain ⟨F,hF,hc⟩:=edge_center_local G hx
  rw [←hc]
  exact tagFrames_intro (f:=id) hF rfl

theorem edge_route_data {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {E:OwnedEdge B} (he:E∈allEdges hI B)
    {x:Vec} (hx:x∈linkedCells G E.src E.dst):
    (∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q) ∧
    (∃ z,(x,z)∈labelRecords G hI B) :=by
  refine ⟨packed_edge_wide G hI B he hx,wireLabel E.wire,?_⟩
  unfold labelRecords
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨E,he,edge_center_record G hI B hx⟩))

theorem edge_goal_ball {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {E:OwnedEdge B} {x:Vec} (hx:x∈linkedCells G E.src E.dst)
    {p q e v:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? x=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (H:InBall (packedAtlas G hI B) p q):q≠e∧q≠v:=by
  obtain ⟨n,hn,Hw⟩:=ball_walk_index (packed_frame_valid G hI B (indexed_center hp).2.2) H
  rw [(indexed_center hp).2.1] at Hw
  have ht:=edge_center_record G hI B hx
  constructor
  · intro h
    subst q
    rw [(indexed_center he).2.1] at Hw
    exact tagged_edge_goal_no_walk G ht goalSmall.1 hn Hw
  · intro h
    subst q
    rw [(indexed_center hv).2.1] at Hw
    exact tagged_edge_goal_no_walk G ht goalSmall.2.1 hn Hw

end HyperbolicBugma.PackedEdgeRouteData
