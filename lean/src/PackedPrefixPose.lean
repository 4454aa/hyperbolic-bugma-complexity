import PackedPrefixPath
import PackedGoalRayPose
import AtlasReindex
import NativePrefixFrames
namespace HyperbolicBugma.PackedPrefixPose
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedPrefixPath
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.ActualRouteFrames HyperbolicBugma.CompleteCutArms
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse HyperbolicBugma.LocalGeometry
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FramePorts
open HyperbolicBugma.Game HyperbolicBugma.HaloFrameAtlas
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas

def outwardFrame (lock:Bool) (i:Fin 4) (j:Nat):Frame:=
  compose (prefixFrame lock i j) (rotationFrame 2)

theorem outward_rotation_valid : frameValid (rotationFrame 2):=by unfold frameValid;native_decide

theorem outward_center (lock:Bool) (i:Fin 4) (j:Nat):
    (outwardFrame lock i j).c0=(prefixFrame lock i j).c0:=by
  unfold outwardFrame
  change shift (prefixFrame lock i j) unitK=(prefixFrame lock i j).c0
  exact HyperbolicBugma.ActualRoomSeparation.shift_unit_center _

theorem reverse_rotation_step :
    nextFrame (rotationFrame 2) 0=compose (nextFrame unitFrame 2) (rotationFrame 2):=by native_decide

theorem outward_succ (lock:Bool) (i:Fin 4) (j:Nat):
    nextFrame (outwardFrame lock i j) 0=outwardFrame lock i (j+1):=by
  unfold outwardFrame
  rw [prefix_frame_succ,nextFrame_shift,reverse_rotation_step,←compose_assoc]
  rw [←nextFrame_shift,compose_unit_right]

theorem outward_valid (lock:Bool) (i:Fin 4) {j:Nat} (hj:j<(cutPrefix lock i).length):
    frameValid (outwardFrame lock i j):=
  compose_valid (prefix_frame_valid lock i hj) outward_rotation_valid

theorem prefix_pose_family {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {P:Point} (hP:P∈sites hI B) {lock:Bool}
    (hr:siteRole hI B P=roleOf lock) (i:Fin 4):
    let fs:=packedAtlas G hI B
    let T:=macroFrame P.1 (S.row P.2)
    ∃ idx:Fin (cutPrefix lock i).length→Nat,∃ head:Fin (cutPrefix lock i).length→Fin 4,
      (∀ j,(fromFrames fs).index.get? (shift T (prefixFrame lock i j.val).c0)=some (idx j))∧
      (∀ j,poseFrame fs (idx j) (compose T (outwardFrame lock i j.val)) (head j))∧
      (∀ (j:Nat) (hj:j+1<(cutPrefix lock i).length),
        step (fullG fs) (idx ⟨j,by omega⟩) (head ⟨j,by omega⟩).val=
          some (idx ⟨j+1,hj⟩,(head ⟨j+1,hj⟩).val)) :=by
  dsimp only
  let fs:=packedAtlas G hI B
  let T:=macroFrame P.1 (S.row P.2)
  have hT:=macro_valid P.1 (S.row P.2)
  have hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas; exact priority_nodup (native_base_nodup S hI B)
  have hV:∀ H∈fs.toList,frameValid H:=fun _ H=>packed_frame_valid G hI B H
  have H:∀ j:Fin (cutPrefix lock i).length,∃ p:Nat,∃ h:Fin 4,
      (fromFrames fs).index.get? (shift T (prefixFrame lock i j.val).c0)=some p∧
      poseFrame fs p (compose T (outwardFrame lock i j.val)) h:=by
    intro j
    obtain ⟨p,hp,hc⟩:=prefix_index_exists G hI B hP hr i j.isLt
    have hm:fs[p]!∈fs.toList:=by rw [getElem!_pos fs p hp];exact Array.mem_toList.mpr (Array.getElem_mem hp)
    obtain ⟨q,hq⟩:=center_index_exists (List.mem_map.mpr ⟨fs[p]!,hm,hc⟩)
    have he:p=q:=array_center_inj hn hp (indexed_center hq).1 (hc.trans (indexed_center hq).2.1.symm)
    subst q
    have hq':(fromFrames fs).index.get? (compose T (outwardFrame lock i j.val)).c0=some p:=by
      change (fromFrames fs).index.get? (shift T (outwardFrame lock i j.val).c0)=some p
      rw [outward_center];exact hq
    obtain ⟨h,hh⟩:=pose_exists (compose_valid hT (outward_valid lock i j.isLt)) hq' hV
    exact ⟨p,h,hq,hh⟩
  classical
  let idx:=fun j:Fin (cutPrefix lock i).length=>Classical.choose (H j)
  let head:=fun j:Fin (cutPrefix lock i).length=>Classical.choose (Classical.choose_spec (H j))
  have HH:∀ j,(fromFrames fs).index.get? (shift T (prefixFrame lock i j.val).c0)=some (idx j)∧
     poseFrame fs (idx j) (compose T (outwardFrame lock i j.val)) (head j):=
       fun j=>Classical.choose_spec (Classical.choose_spec (H j))
  refine ⟨idx,head,fun j=>(HH j).1,fun j=>(HH j).2,?_⟩
  intro j hj
  let a:Fin (cutPrefix lock i).length:=⟨j,by omega⟩
  let b:Fin (cutPrefix lock i).length:=⟨j+1,hj⟩
  have Hstep:nextFrame (compose T (outwardFrame lock i a.val)) 0=compose T (outwardFrame lock i b.val):=by
    rw [nextFrame_shift,outward_succ]
  have ha:(fromFrames fs).index.get? (compose T (outwardFrame lock i a.val)).c0=some (idx a):=by
    change (fromFrames fs).index.get? (shift T (outwardFrame lock i a.val).c0)=some (idx a)
    rw [outward_center];exact (HH a).1
  have hb:(fromFrames fs).index.get? (nextFrame (compose T (outwardFrame lock i a.val)) 0).c0=some (idx b):=by
    rw [Hstep]
    change (fromFrames fs).index.get? (shift T (outwardFrame lock i b.val).c0)=some (idx b)
    rw [outward_center];exact (HH b).1
  have hc:poseFrame fs (idx b) (nextFrame (compose T (outwardFrame lock i a.val)) 0) (head b):=by rw [Hstep];exact (HH b).2
  exact pose_forward (compose_valid hT (outward_valid lock i a.isLt)) (HH a).2 hc ha hb hV

end HyperbolicBugma.PackedPrefixPose
