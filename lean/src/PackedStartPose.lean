import StartSiteFacts
import PackedGoalActualFast
import PackedRouteGap
import PackedRegionVacancy
namespace HyperbolicBugma.PackedStartPose
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.Game HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.PackedGoalSteps HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedGoalActualFast
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedLabels
open HyperbolicBugma.StartSiteFacts HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.CenteredBalls
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

def startHeroFrame : Frame := nextFrame origin 1
def startHeartFrame : Frame := origin

theorem local_start : frameValid startHeroFrame ∧ frameValid startHeartFrame ∧
    startHeroFrame.c0∈ball3.map Frame.c0 ∧ startHeartFrame.c0∈ball3.map Frame.c0 ∧
    startHeroFrame.c0≠startHeartFrame.c0 ∧ (nextFrame startHeroFrame 3).c0=startHeartFrame.c0 := by unfold frameValid; native_decide

theorem start_indices {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) :
    let p:=socketSite B .start
    let fs:=packedAtlas G hI B
    let T:=macroFrame p.1 (S.row p.2)
    ∃ hero heart h ah:Nat,
      (fromFrames fs).index.get? (shift T startHeroFrame.c0)=some hero ∧
      (fromFrames fs).index.get? (shift T startHeartFrame.c0)=some heart ∧
      hero≠heart ∧ step (fullG fs) hero h=some (heart,ah) := by
  dsimp only
  let p:=socketSite B .start
  let fs:=packedAtlas G hI B
  let T:=macroFrame p.1 (S.row p.2)
  have hp:=start_site_mem hI B
  have hr:=start_site_plain hI B
  have hi:(1:Fin 4)∈activeSides hI B p:=by rw [start_active_exact hI B];simp
  have hF:=macro_valid p.1 (S.row p.2)
  have hm1:shift T startHeroFrame.c0∈fs.toList.map Frame.c0:=goal_ball_present G hI B hp hr hi local_start.2.2.1
  have hm2:shift T startHeartFrame.c0∈fs.toList.map Frame.c0:=goal_ball_present G hI B hp hr hi local_start.2.2.2.1
  obtain ⟨a,ha⟩:=center_index_exists hm1
  obtain ⟨b,hb⟩:=center_index_exists hm2
  have hab:a≠b:=by
    intro he
    subst b
    have H1:fs[a]!.c0=shift T startHeroFrame.c0:=(indexed_center ha).2.1
    have H2:fs[a]!.c0=shift T startHeartFrame.c0:=(indexed_center hb).2.1
    exact local_start.2.2.2.2.1 (shift_inj_frame T hF.1 (H1.symm.trans H2))
  have hTF:frameValid (compose T startHeroFrame):=by
    exact compose_valid hF local_start.1
  have hnext:(nextFrame (compose T startHeroFrame) 3).c0=shift T startHeartFrame.c0:=by
    rw [nextFrame_shift]
    change shift T (nextFrame startHeroFrame 3).c0=shift T startHeartFrame.c0
    rw [local_start.2.2.2.2.2]
  have hb':(fromFrames fs).index.get? (nextFrame (compose T startHeroFrame) 3).c0=some b:=by rw [hnext]; exact hb
  obtain ⟨h,ah,hs⟩:=step_between hTF (d:=3) ha hb' (fun F H=>packed_frame_valid G hI B H)
  exact ⟨a,b,h,ah,ha,hb,hab,hs⟩

end HyperbolicBugma.PackedStartPose
