import PackedGoalActualFast
namespace HyperbolicBugma.PackedGoalAttackPose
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem attack_axis {fs:Array Frame} {T:Frame} (hT:frameValid T)
    (hvalid:∀ H∈fs.toList,frameValid H)
    {a e u : Nat}
    (ha:(fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some a)
    (he:(fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e)
    (hu:(fromFrames fs).index.get? (shift T unitK)=some u) :
    ∃ h ah ed, h<4 ∧ step (fullG fs) a h=some (u,ah) ∧
      step (fullG fs) a ((h+2)%4)=some (e,ed) := by
  let F:=compose T goalAttackFrame
  have hF:=compose_valid hT goal_local_valid.2.2
  have A:=indexed_center ha
  have E:=indexed_center he
  have U:=indexed_center hu
  have hA:=hvalid _ A.2.2
  have hE:=hvalid _ E.2.2
  have hU:=hvalid _ U.2.2
  obtain ⟨j,hj⟩:=same_center_rotation F fs[a]! hF.1 hA.1 A.2.1.symm hF.2.1 hA.2.1
  let d:=unshiftPort 0 j
  let b:=unshiftPort 2 j
  have hOpp:∀ k:Fin 4,(unshiftPort 2 k).val=((unshiftPort 0 k).val+2)%4:=by decide
  have heq:b.val=(d.val+2)%4:=hOpp j
  have hU' : (nextFrame F 0).c0=shift T unitK:=by
    rw [nextFrame_shift]; exact congrArg (shift T) goal_local_checked.2.2.1
  have hE' : (nextFrame F 2).c0=shift T goalEnemyFrame.c0:=by
    rw [nextFrame_shift]; exact congrArg (shift T) goal_local_checked.2.2.2.1
  have hnU:(neighborsOf fs[a]!)[d.val ]! = (shift T unitK):=by
    rw [neighbor_index _ d,hj,neighboring_ports_rotate,unshift_right]
    exact hU'
  have hnE:(neighborsOf fs[a]!)[b.val ]! = (shift T goalEnemyFrame.c0):=by
    rw [neighbor_index _ b,hj,neighboring_ports_rotate,unshift_right]
    exact hE'
  obtain ⟨l,hl⟩:=same_center_rotation (nextFrame F 0) fs[u]! (nextFrame_gram F 0 hF.1)
    hU.1 (U.2.1.trans hU'.symm).symm (nextFrame_det F 0 hF.2.1) hU.2.1
  obtain ⟨m,hm⟩:=same_center_rotation (nextFrame F 2) fs[e]! (nextFrame_gram F 2 hF.1)
    hE.1 (E.2.1.trans hE'.symm).symm (nextFrame_det F 2 hF.2.1) hE.2.1
  let x:=unshiftPort 2 l
  let y:=unshiftPort 0 m
  have hx:(neighborsOf fs[u]!)[x.val ]! = fs[a]!.c0:=by
    rw [neighbor_index _ x,hl,neighboring_ports_rotate,unshift_right]
    exact (next_back F 0).trans A.2.1.symm
  have hy:(neighborsOf fs[e]!)[y.val ]! = fs[a]!.c0:=by
    rw [neighbor_index _ y,hm,neighboring_ports_rotate,unshift_right]
    exact (next_back F 2).trans A.2.1.symm
  refine ⟨d.val,(x.val+2)%4,(y.val+2)%4,d.isLt,
    atlas_step_some fs (fullG fs).sweep A.1 d.isLt x.isLt (by rwa [hnU]) hU.1 hx,?_⟩
  rw [←heq]
  exact atlas_step_some fs (fullG fs).sweep A.1 b.isLt y.isLt (by rwa [hnE]) hE.1 hy

end HyperbolicBugma.PackedGoalAttackPose
