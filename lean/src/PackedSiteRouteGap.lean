import PackedWideRouteCenters
import PackedGoalGap
namespace HyperbolicBugma.PackedSiteRouteGap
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
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.HubPacking
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges
open HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalGap HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualRoomSeparation
set_option maxHeartbeats 150000

theorem blank_center_box {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point}
    {i:Fin 4} (hi:i∈activeSides hI B p) {x:Vec} (hx:x∈emptySpoke (G.horiz p.2) i):
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) x) :=by
  have hv:Future x∧dot x x=Phi.one:=⟨(empty_spoke_cell (G.horiz p.2) i hx).1,(empty_spoke_cell (G.horiz p.2) i hx).2.1⟩
  obtain ⟨F,hF,hc⟩:=widen_has_center (xs:=(activeSides hI B p).flatMap (emptySpoke (G.horiz p.2))) (List.mem_flatMap.mpr ⟨i,hi,hx⟩) hv
  have H:F∈armLocal G p .plain (activeSides hI B p):=hF
  obtain ⟨hf,hb⟩:=armLocal_bound G p _ _ H
  rw [←hc]
  exact install_box hf hb

theorem arm_center_box {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (i:Fin 4) {x:Vec} (hx:x∈(G.device p.2 lock).arms i):
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) x) :=by
  have hv:Future x∧dot x x=Phi.one:=⟨((G.device p.2 lock).armBound i x hx).1,((G.device p.2 lock).armBound i x hx).2.1⟩
  obtain ⟨F,hF,hc⟩:=widen_has_center (xs:=(List.finRange 4).flatMap (G.device p.2 lock).arms) (List.mem_flatMap.mpr ⟨i,(show ∀ i:Fin 4,i∈List.finRange 4 from by decide) i,hx⟩) hv
  have H:F∈armLocal G p (roleOf lock) (activeSides hI B p):=by rw [arm_role]; exact hF
  obtain ⟨hf,hb⟩:=armLocal_bound G p _ _ H
  rw [←hc]
  exact install_box hf hb

theorem site_box_goal_ball {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {a:Point} (ha:a≠socketSite B .goal) {x:Vec}
    (hbox:BoxTube S a.1 a.2 x) {p q e v:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? x=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (H:InBall (packedAtlas G hI B) p q):q≠e∧q≠v:=by
  obtain ⟨n,hn,Hw⟩:=ball_walk_index (packed_frame_valid G hI B (indexed_center hp).2.2) H
  rw [(indexed_center hp).2.1] at Hw
  constructor
  · intro h
    subst q
    rw [(indexed_center he).2.1] at Hw
    have hg:=box_pair_clear (point_ne_coords ha) hbox (small_box (S:=S) (p:=socketSite B .goal) goalSmall.1)
    exact no_short_walk hg (by omega) Hw
  · intro h
    subst q
    rw [(indexed_center hv).2.1] at Hw
    have hg:=box_pair_clear (point_ne_coords ha) hbox (small_box (S:=S) (p:=socketSite B .goal) goalSmall.2.1)
    exact no_short_walk hg (by omega) Hw

end HyperbolicBugma.PackedSiteRouteGap
