import StartSiteFacts
import PackedGoalRayActual
import PackedTerminalLabelFullFast
namespace HyperbolicBugma.PackedStartBallLabel
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedCutLabels HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.CutArmRay
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripStockCore HyperbolicBugma.StripLayout
open HyperbolicBugma.StripRoutes
open HyperbolicBugma.StartSiteFacts HyperbolicBugma.PackedGoalPresence HyperbolicBugma.FermiEmptyModule
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas siteRole socketSite sites cutTags siteTags
theorem start_socketAt {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {d:Fin 4} {s:Socket}
    (H:socketAt B (socketSite B .start) d=some s):s=.start:=by
  obtain ⟨hs,hsite,_⟩:=socketAt_sound hI B H
  apply start_block_socket hI B hs
  have hh:=congrArg Prod.fst hsite
  unfold socketSite at hh
  change 6*(socketPort B s).block+2=6*(socketPort B .start).block+2 at hh
  omega

theorem start_side_label {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    sideLabel hI B (socketSite B .start) 1=some (loc B .start):=by
  unfold sideLabel
  rw [start_site_plain hI B]
  simp only [show SiteRole.plain≠SiteRole.cross by decide,if_false]
  have H:=socketAt_complete hI B (s:=.start) hI.start
  change socketAt B (socketSite B .start) 1=some Socket.start at H
  rw [H]

theorem start_plain_tags_all {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} {z:Node}
    (h:(x,z)∈plainTags G hI B (socketSite B .start)):z=loc B .start:=by
  unfold plainTags at h
  rcases List.mem_append.mp h with H|H
  · obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp H
    obtain ⟨hz,_⟩:=tagFrames_mem hd
    cases he:socketAt B (socketSite B .start) d with
    | none=>simp [he] at hz
    | some s=>
      have hs:=start_socketAt hI B he
      subst s
      simpa [he] using hz.symm
  · obtain ⟨d,hd,hD⟩:=List.mem_flatMap.mp H
    have he:=start_side_only hI B hd
    subst d
    have hz:sideLabel hI B (socketSite B .start) 1=some z:=(tagFrames_mem hD).1
    rw [start_side_label hI B] at hz
    exact (Option.some.inj hz).symm

theorem start_ball_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec} (hx:x∈ball3.map Frame.c0):
    (shift (macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)) x,loc B .start)
      ∈plainTags G hI B (socketSite B .start):=by
  obtain ⟨D,hD,hEq⟩:=List.mem_map.mp (ball_present_local hx)
  unfold plainTags
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨1,start_active hI B,?_⟩
  rw [start_side_label hI B]
  apply List.mem_map.mpr
  refine ⟨D,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨unitK,origin_spoke (G.horiz (socketSite B .start).2) 1,hD⟩
  · exact congrArg (fun q=>(shift (macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)) q,loc B .start)) hEq

end HyperbolicBugma.PackedStartBallLabel
