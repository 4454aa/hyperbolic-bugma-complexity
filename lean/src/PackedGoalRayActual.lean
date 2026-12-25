import PackedGoalRayPose
import PackedGoalStock
namespace HyperbolicBugma.PackedGoalRayActual
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts HyperbolicBugma.RayPaths
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualRouteFrames HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalActualFast HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.HubPacking HyperbolicBugma.GadgetSource HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.PackedGoalRayPose
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas

theorem goal_ray_actual {S:GridScale} (G:GridFamily S)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {r e:Nat}
    (hR:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalAttackFrame.c0)=some r)
    (hE:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e):
    let fs:=packedAtlas G hI B
    let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
    ∃ q p a:Nat,∃ rh qh h ah:Fin 4,∃ ed:Nat,
      (fromFrames fs).index.get? (shift T anchorFrame.c0)=some q ∧
      (fromFrames fs).index.get? (shift T terminalFrame.c0)=some p ∧
      (fromFrames fs).index.get? (shift T attachedFrame.c0)=some a ∧
      step (fullG fs) r rh.val=some (q,qh.val) ∧
      step (fullG fs) q qh.val=some (p,h.val) ∧
      step (fullG fs) p h.val=some (a,ah.val) ∧
      step (fullG fs) r ((rh.val+2)%4)=some (e,ed) := by
  dsimp only
  let t:=socketSite B .goal
  let fs:=packedAtlas G hI B
  let T:=macroFrame t.1 (S.row t.2)
  have hv:∀ H∈fs.toList,frameValid H:=fun H h=>packed_frame_valid G hI B h
  have hm:=goal_site_mem hI B
  have hp:=goal_site_plain hI B
  have hi:=goal_active hI B
  have mQ:shift T anchorFrame.c0∈fs.toList.map Frame.c0:=
    goal_ball_present G hI B hm hp hi goal_ray_local.2.2.2.2.2.1
  have mP:shift T terminalFrame.c0∈fs.toList.map Frame.c0:=
    goal_ball_present G hI B hm hp hi goal_ray_local.2.2.2.2.2.2.1
  have mA:shift T attachedFrame.c0∈fs.toList.map Frame.c0:=
    goal_ball_present G hI B hm hp hi goal_ray_local.2.2.2.2.2.2.2
  obtain ⟨q,hq⟩:=center_index_exists mQ
  obtain ⟨p,hp'⟩:=center_index_exists mP
  obtain ⟨a,ha⟩:=center_index_exists mA
  obtain ⟨rh,qh,h,ah,ed,H1,H2,H3,H4⟩:=ray_poses_generic (macro_valid t.1 (S.row t.2)) hv hR hq hp' ha hE
  exact ⟨q,p,a,rh,qh,h,ah,ed,hq,hp',ha,H1,H2,H3,H4⟩

end HyperbolicBugma.PackedGoalRayActual
