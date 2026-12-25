import PackedGoalRayActual
import PackedTerminalLabelFullFast
namespace HyperbolicBugma.PackedGoalLabel
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedCutLabels HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.CutArmRay
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripStockCore HyperbolicBugma.StripLayout
open HyperbolicBugma.StripRoutes
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PackedGoalPresence HyperbolicBugma.FermiEmptyModule
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas siteRole socketSite sites cutTags siteTags
theorem goal_socketAt {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {d:Fin 4} {s:Socket}
    (H:socketAt B (socketSite B .goal) d=some s):s=.goal:=by
  obtain ⟨hs,hsite,_⟩:=socketAt_sound hI B H
  apply goal_block_socket hI B hs
  have hh:=congrArg Prod.fst hsite
  unfold socketSite at hh
  change 6*(socketPort B s).block+2=6*(socketPort B .goal).block+2 at hh
  omega

theorem goal_side_label {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    sideLabel hI B (socketSite B .goal) 1=some (loc B .goal):=by
  unfold sideLabel
  rw [goal_site_plain hI B]
  simp only [show SiteRole.plain≠SiteRole.cross by decide,if_false]
  have H:=socketAt_complete hI B (s:=.goal) hI.goal
  change socketAt B (socketSite B .goal) 1=some Socket.goal at H
  rw [H]

theorem goal_plain_tags_all {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} {z:Node}
    (h:(x,z)∈plainTags G hI B (socketSite B .goal)):z=loc B .goal:=by
  unfold plainTags at h
  rcases List.mem_append.mp h with H|H
  · obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp H
    obtain ⟨hz,_⟩:=tagFrames_mem hd
    cases he:socketAt B (socketSite B .goal) d with
    | none=>simp [he] at hz
    | some s=>
      have hs:=goal_socketAt hI B he
      subst s
      simpa [he] using hz.symm
  · obtain ⟨d,hd,hD⟩:=List.mem_flatMap.mp H
    have he:=goal_side_only hI B hd
    subst d
    have hz:sideLabel hI B (socketSite B .goal) 1=some z:=(tagFrames_mem hD).1
    rw [goal_side_label hI B] at hz
    exact (Option.some.inj hz).symm

theorem goal_ball_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} (hx:x∈ball3.map Frame.c0):
    (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x,loc B .goal)
      ∈plainTags G hI B (socketSite B .goal):=by
  obtain ⟨D,hD,hEq⟩:=List.mem_map.mp (ball_present_local hx)
  unfold plainTags
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨1,goal_active hI B,?_⟩
  rw [goal_side_label hI B]
  apply List.mem_map.mpr
  refine ⟨D,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨unitK,origin_spoke (G.horiz (socketSite B .goal).2) 1,hD⟩
  · exact congrArg (fun q=>(shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) q,loc B .goal)) hEq

end HyperbolicBugma.PackedGoalLabel
