import PackedGoalPlacement
import FullAtlasGeometry
import AtlasReciprocalExact
namespace HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts HyperbolicBugma.RayPaths
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalPlacement HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.HubPacking HyperbolicBugma.GadgetSource HyperbolicBugma.PriorityAtlas
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem step_between {fs : Array Frame} {F : Frame} (hF:frameValid F)
    {d:Fin 4} {p q:Nat}
    (hp:(fromFrames fs).index.get? F.c0=some p)
    (hq:(fromFrames fs).index.get? (nextFrame F d.val).c0=some q)
    (hvalid:∀ H∈fs.toList,frameValid H) :
    ∃ a b:Nat,step (fullG fs) p a=some (q,b) := by
  have P:=indexed_center hp
  have Q:=indexed_center hq
  have hP:=hvalid _ P.2.2
  have hQ:=hvalid _ Q.2.2
  obtain ⟨j,hj⟩:=same_center_rotation F fs[p]! hF.1 hP.1 P.2.1.symm hF.2.1 hP.2.1
  obtain ⟨k,hk⟩:=same_center_rotation (nextFrame F d.val) fs[q]!
    (nextFrame_gram F d hF.1) hQ.1 Q.2.1.symm (nextFrame_det F d hF.2.1) hQ.2.1
  let a:=unshiftPort d j
  let b:=unshiftPort (StraightFrames.opposite d) k
  have ha:(neighborsOf fs[p]!)[a.val]! = (nextFrame F d.val).c0:=by
    rw [neighbor_index _ a,hj,neighboring_ports_rotate,unshift_right]
  have hb:(neighborsOf fs[q]!)[b.val]! = fs[p]!.c0:=by
    rw [neighbor_index _ b,hk,neighboring_ports_rotate,unshift_right,next_back,P.2.1]
  refine ⟨a.val,(b.val+2)%4,?_⟩
  exact atlas_step_some fs (fullG fs).sweep P.1 a.isLt b.isLt (by rwa [ha]) hQ.1 hb

theorem center_index_exists {fs:Array Frame} {q:Vec} (h:q∈fs.toList.map Frame.c0):
    ∃ p,(fromFrames fs).index.get? q=some p := by
  have hh:((fromFrames fs).index.get? q).isSome=true:=(fromFrames_index fs q).mpr h
  cases he:(fromFrames fs).index.get? q with
  | none=>rw [he] at hh; contradiction
  | some p=>exact ⟨p,rfl⟩

end HyperbolicBugma.PackedGoalSteps
