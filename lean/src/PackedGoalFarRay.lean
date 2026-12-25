import PackedGoalRayFinish
import WideOrientationLift
import FermiRayContinuation
namespace HyperbolicBugma.PackedGoalFarRay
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
open HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedLockRegions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.LockedInventory HyperbolicBugma.LongLock HyperbolicBugma.CarrierActions
open HyperbolicBugma.FermiGridSources HyperbolicBugma.LorentzCone HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiAllCardinals HyperbolicBugma.FermiRayContinuation
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.WideOrientationLift HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FieldMetric HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiStrongGridHorizontal
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance

def rayFrame : Nat→Frame
  | 0=>anchorFrame
  | n+1=>nextFrame (rayFrame n) 0

theorem ray_local_checked : ∀ n:Fin 18,
    (rayFrame n.val).c0=shift (cardFrame 1) (eastCenter n.val) ∧
    (Future (rayFrame n.val).c0 ∧ closeSq (2^44) unitK (rayFrame n.val).c0) := by native_decide

theorem ray_valid : ∀ n:Fin 18,frameValid (rayFrame n.val) := by unfold frameValid; native_decide

theorem ray_distinct : ∀ i j:Fin 18,(rayFrame i.val).c0=(rayFrame j.val).c0→i=j:=by native_decide

theorem ray_remote : ∀ i:Fin 18,(rayFrame i.val).c0≠goalEnemyFrame.c0 ∧ (rayFrame i.val).c0≠goalSupportFrame.c0:=by native_decide

theorem earthen_far_checked :
    closeSq (2^44) unitK (eastCenter 17) ∧
    ¬closeSq (4^6) (rayFrame 16).c0 goalEnemyFrame.c0 ∧
    ¬closeSq (4^6) (rayFrame 16).c0 goalSupportFrame.c0 := by native_decide

theorem rayIndex_large (S:GridScale):17<S.V:=by
  have hC:(2^44:Int)≤(2^29)*S.R:=by have :=S.hT;have :=S.hRT;omega
  have hP:0<(2^29:Int)*S.R:=by have :=S.hT;have :=S.hRT;omega
  exact ray_index_order hP (close_mono unitK_future (ray_actual 17).2 (by decide) hC earthen_far_checked.1) S.vFar

theorem steps_contains {A:Type} (f:Nat→A) {m i n:Nat} (h:i≤n) (h':n≤i+m):f n∈steps f m i:=by
  induction m generalizing i with
  | zero=>have he:n=i:=by omega
          simp [steps,he]
  | succ m ih=>
    rw [steps]
    by_cases he:n=i
    · subst n;exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

theorem ray_in_spoke {S:GridScale} {j:Nat} (H:HorizontalTemplate S j) (n:Fin 18):
    (rayFrame n.val).c0∈emptySpoke H 1:=by
  rw [(ray_local_checked n).1]
  apply List.mem_map.mpr
  refine ⟨eastCenter n.val,?_,rfl⟩
  apply steps_contains _ (by omega)
  change n.val≤0+S.V
  have :=rayIndex_large S
  omega

theorem ray_pose_family {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    let fs:=packedAtlas G hI B
    let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
    ∃ idx:Fin 18→Nat, ∃ head:Fin 18→Fin 4,
      (∀ n,(fromFrames fs).index.get? (shift T (rayFrame n.val).c0)=some (idx n)) ∧
      (∀ n,poseFrame fs (idx n) (compose T (rayFrame n.val)) (head n)) ∧
      (∀ n:Fin 17,step (fullG fs) (idx ⟨n.val,by omega⟩) (head ⟨n.val,by omega⟩).val=
        some (idx ⟨n.val+1,by omega⟩,(head ⟨n.val+1,by omega⟩).val)) ∧
      (∀ n,WideAt fs (idx n)) := by
  dsimp only
  let p:=socketSite B .goal
  let fs:=packedAtlas G hI B
  let T:=macroFrame p.1 (S.row p.2)
  have hT:=macro_valid p.1 (S.row p.2)
  have hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hv:∀ H∈fs.toList,frameValid H:=fun _ H=>packed_frame_valid G hI B H
  have H:(∀ n:Fin 18,∃ i,∃ h:Fin 4,
      (fromFrames fs).index.get? (shift T (rayFrame n.val).c0)=some i∧
      poseFrame fs i (compose T (rayFrame n.val)) h ∧ WideAt fs i):=by
    intro n
    obtain ⟨j,hj,hjc,hw⟩:=packed_blank_wide G hI B (goal_site_mem hI B) (goal_site_plain hI B)
      (goal_active hI B) (ray_in_spoke (G.horiz p.2) n)
    have hmem:fs[j]!∈fs.toList:=by rw [getElem!_pos fs j hj];exact Array.mem_toList.mpr (Array.getElem_mem hj)
    have hmem':shift T (rayFrame n.val).c0∈fs.toList.map Frame.c0:=
      List.mem_map.mpr ⟨fs[j]!,hmem,hjc⟩
    obtain ⟨i,hi⟩:=center_index_exists hmem'
    have he:i=j:=array_center_inj hn (indexed_center hi).1 hj ((indexed_center hi).2.1.trans hjc.symm)
    subst i
    obtain ⟨h,hh⟩:=pose_exists (compose_valid hT (ray_valid n)) hi hv
    exact ⟨j,h,hi,hh,hw⟩
  classical
  let idx:Fin 18→Nat:=fun n=>Classical.choose (H n)
  let head:Fin 18→Fin 4:=fun n=>Classical.choose (Classical.choose_spec (H n))
  have HH:∀ n,(fromFrames fs).index.get? (shift T (rayFrame n.val).c0)=some (idx n) ∧
      poseFrame fs (idx n) (compose T (rayFrame n.val)) (head n) ∧ WideAt fs (idx n):=
    fun n=>Classical.choose_spec (Classical.choose_spec (H n))
  have Hi:=fun n=>(HH n).1
  have Hh:=fun n=>(HH n).2.1
  have Hw:=fun n=>(HH n).2.2
  refine ⟨idx,head,Hi,Hh,?_,Hw⟩
  intro n
  let i:Fin 18:=⟨n.val,by omega⟩
  let j:Fin 18:=⟨n.val+1,by omega⟩
  have he:nextFrame (compose T (rayFrame i.val)) 0=compose T (rayFrame j.val):=by
    rw [nextFrame_shift]
    rfl
  have hj:(fromFrames fs).index.get? (nextFrame (compose T (rayFrame i.val)) 0).c0=some (idx j):=by
    rw [he];exact Hi j
  have Hjj:poseFrame fs (idx j) (nextFrame (compose T (rayFrame i.val)) 0) (head j):=by rw [he];exact Hh j
  exact pose_forward (compose_valid hT (ray_valid i)) (Hh i) Hjj (Hi i) hj hv

end HyperbolicBugma.PackedGoalFarRay
