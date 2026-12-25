import OuterStepCore
import OuterCases
import WorldClearGeneral
import TimerGoalFinish
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
set_option maxHeartbeats 1000000

theorem world_slot_clear {n j e eh v vh : Nat} {get : Nat→Seed}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hj : j<(pFrames n).size) (H : worldFree (parkedN n) (pFrames n)[j]!.c0) :
    clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j := by
  obtain ⟨hpark,he,hv⟩:=H
  refine ⟨by simpa [timerInitialGeometry,periodic_rows_size] using hj,?_,?_,
    inventory_none_from_geometry hn hg hG hpark he hv⟩
  · intro he';subst j;exact he hG.2.2.2.2.1
  · intro he';subst j;exact hv hG.2.2.2.2.2.1

theorem goal_pose_index {n e eh v vh p h : Nat} {F : Frame}
    (hG : GoalLabels n e eh v vh) (P : FramePose n F p h) (he : F.c0=goalCells[0]!) : p=e :=
  array_center_inj (pFrames_nodup n) P.1 hG.1 ((framePose_center P).trans (he.trans hG.2.2.2.2.1.symm))

theorem support_pose_index {n e eh v vh p h : Nat} {F : Frame}
    (hG : GoalLabels n e eh v vh) (P : FramePose n F p h) (he : F.c0=goalCells[1]!) : p=v :=
  array_center_inj (pFrames_nodup n) P.1 hG.2.1 ((framePose_center P).trans (he.trans hG.2.2.2.2.2.1.symm))

theorem goal_world_open {n e eh v vh : Nat} (hG : GoalLabels n e eh v vh) : goalCells[0]!∈periodicMap n := by
  rw [←hG.2.2.2.2.1]
  have H : (pFrames n)[e]!∈(pFrames n).toList := by
    rw [getElem!_pos (pFrames n) e hG.1]
    exact Array.mem_toList.mpr (Array.getElem_mem hG.1)
  have h:=List.mem_map.mpr (show ∃ F∈(pFrames n).toList,F.c0=(pFrames n)[e]!.c0 from ⟨_,H,rfl⟩)
  simpa [pFrames,periodic_centers] using h

end HyperbolicBugma.GlobalTransport
