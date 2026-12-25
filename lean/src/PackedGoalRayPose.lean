import PackedGoalThreeActions
import PackedGoalPresence
import GoalSiteFacts
namespace HyperbolicBugma.PackedGoalRayPose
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
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PrivateHubExpansion
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def poseFrame (fs:Array Frame) (p:Nat) (F:Frame) (h:Fin 4):Prop :=
  ∃ j:Fin 4,fs[p]! = compose F (rotationFrame j) ∧ h=unshiftPort 0 j

theorem pose_exists {fs:Array Frame} {p:Nat} {F:Frame} (hF:frameValid F)
    (hp:(fromFrames fs).index.get? F.c0=some p)
    (hv:∀ H∈fs.toList,frameValid H) :
    ∃ h:Fin 4,poseFrame fs p F h := by
  have P:=indexed_center hp
  have hP:=hv _ P.2.2
  obtain ⟨j,hj⟩:=same_center_rotation F fs[p]! hF.1 hP.1 P.2.1.symm hF.2.1 hP.2.1
  exact ⟨unshiftPort 0 j,j,hj,rfl⟩

theorem pose_forward {fs:Array Frame} {p q:Nat} {F:Frame} {h k:Fin 4}
    (hF:frameValid F) (hp:poseFrame fs p F h) (hq:poseFrame fs q (nextFrame F 0) k)
    (hi:(fromFrames fs).index.get? F.c0=some p)
    (hj:(fromFrames fs).index.get? (nextFrame F 0).c0=some q)
    (hv:∀ H∈fs.toList,frameValid H) :
    step (fullG fs) p h.val=some (q,k.val):=by
  have P:=indexed_center hi
  have Q:=indexed_center hj
  obtain ⟨a,ha,rfl⟩:=hp
  obtain ⟨b,hb,rfl⟩:=hq
  let u:=unshiftPort 0 a
  let v:=unshiftPort 2 b
  have he:∀ j:Fin 4,((unshiftPort 2 j).val+2)%4=(unshiftPort 0 j).val:=by decide
  have hf:(neighborsOf fs[p]!)[u.val]! = (nextFrame F 0).c0:=by
    rw [neighbor_index _ u,ha,neighboring_ports_rotate,unshift_right]
    rfl
  have hr:(neighborsOf fs[q]!)[v.val]! = fs[p]!.c0:=by
    rw [neighbor_index _ v,hb,neighboring_ports_rotate,unshift_right]
    exact (next_back F 0).trans P.2.1.symm
  have H:=atlas_step_some fs (fullG fs).sweep P.1 u.isLt v.isLt (by rwa [hf]) (hv _ Q.2.2).1 hr
  rw [he b] at H
  exact H

def anchorFrame:Frame:=nextFrame goalAttackFrame 0
def terminalFrame:Frame:=nextFrame anchorFrame 0
def attachedFrame:Frame:=nextFrame terminalFrame 0

theorem goal_ray_local :
  frameValid anchorFrame ∧ frameValid terminalFrame ∧ frameValid attachedFrame ∧
  anchorFrame.c0=unitK ∧ terminalFrame.c0=(nextFrame origin 2).c0 ∧
  anchorFrame.c0∈ball3.map Frame.c0 ∧ terminalFrame.c0∈ball3.map Frame.c0 ∧
  attachedFrame.c0∈ball3.map Frame.c0 := by unfold frameValid;native_decide

theorem ray_poses_generic {fs:Array Frame} {T:Frame} (hT:frameValid T)
    (hv:∀ H∈fs.toList,frameValid H)
    {r q p a e:Nat}
    (hR:(fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some r)
    (hQ:(fromFrames fs).index.get? (shift T anchorFrame.c0)=some q)
    (hP:(fromFrames fs).index.get? (shift T terminalFrame.c0)=some p)
    (hA:(fromFrames fs).index.get? (shift T attachedFrame.c0)=some a)
    (hE:(fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e):
    ∃ rh qh h ah:Fin 4, ∃ ed:Nat,
      step (fullG fs) r rh.val=some (q,qh.val) ∧
      step (fullG fs) q qh.val=some (p,h.val) ∧
      step (fullG fs) p h.val=some (a,ah.val) ∧
      step (fullG fs) r ((rh.val+2)%4)=some (e,ed) := by
  let F:=compose T goalAttackFrame
  let F1:=nextFrame F 0
  let F2:=nextFrame F1 0
  let F3:=nextFrame F2 0
  have he1:F1=compose T anchorFrame:=nextFrame_shift _ _ _
  have he2:F2=compose T terminalFrame:=by unfold F2;rw [he1,nextFrame_shift];rfl
  have he3:F3=compose T attachedFrame:=by unfold F3;rw [he2,nextFrame_shift];rfl
  have hF:=compose_valid hT goal_local_valid.2.2
  have hF1:frameValid F1:=he1 ▸ compose_valid hT goal_ray_local.1
  have hF2:frameValid F2:=he2 ▸ compose_valid hT goal_ray_local.2.1
  have hF3:frameValid F3:=he3 ▸ compose_valid hT goal_ray_local.2.2.1
  have hQ':(fromFrames fs).index.get? F1.c0=some q:=by rw [he1];exact hQ
  have hP':(fromFrames fs).index.get? F2.c0=some p:=by rw [he2];exact hP
  have hA':(fromFrames fs).index.get? F3.c0=some a:=by rw [he3];exact hA
  obtain ⟨rh,hrh⟩:=pose_exists hF hR hv
  obtain ⟨qh,hqh⟩:=pose_exists hF1 hQ' hv
  obtain ⟨h,hh⟩:=pose_exists hF2 hP' hv
  obtain ⟨ah,hah⟩:=pose_exists hF3 hA' hv
  have H1:=pose_forward hF hrh hqh hR hQ' hv
  have H2:=pose_forward hF1 hqh hh hQ' hP' hv
  have H3:=pose_forward hF2 hh hah hP' hA' hv
  have he':(fromFrames fs).index.get? (nextFrame F 2).c0=some e:=by
    unfold F
    rw [nextFrame_shift]
    change (fromFrames fs).index.get? (shift T (nextFrame goalAttackFrame 2).c0)=some e
    rw [goal_local_checked.2.2.2.1];exact hE
  obtain ⟨j,hj,hje⟩:=hrh
  have hg:((rh.val+2)%4)=(unshiftPort 2 j).val:=by
    rw [hje]
    have hn:∀ i:Fin 4,((unshiftPort 0 i).val+2)%4=(unshiftPort 2 i).val:=by decide
    exact hn j
  have R:=indexed_center hR
  have E:=indexed_center hE
  have hEF:=hv _ E.2.2
  obtain ⟨k,hk⟩:=same_center_rotation (nextFrame F 2) fs[e]! (nextFrame_gram F 2 hF.1)
    hEF.1 (indexed_center he').2.1.symm (nextFrame_det F 2 hF.2.1) hEF.2.1
  let d:=unshiftPort 2 j
  let b:=unshiftPort 0 k
  have hn:(neighborsOf fs[r]!)[d.val]! = (nextFrame F 2).c0:=by
    rw [neighbor_index _ d,hj,neighboring_ports_rotate,unshift_right]
    rfl
  have hb:(neighborsOf fs[e]!)[b.val]! = fs[r]!.c0:=by
    rw [neighbor_index _ b,hk,neighboring_ports_rotate,unshift_right]
    exact (next_back F 2).trans R.2.1.symm
  refine ⟨rh,qh,h,ah,(b.val+2)%4,H1,H2,H3,?_⟩
  rw [hg]
  exact atlas_step_some fs (fullG fs).sweep R.1 d.isLt b.isLt (by rwa [hn]) hEF.1 hb

end HyperbolicBugma.PackedGoalRayPose
