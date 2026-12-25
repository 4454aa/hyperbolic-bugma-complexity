import GuardStepAudit
import GuardGeometry19
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GuardedScan

def lockQList19 := queryPoints (activeFrames HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 19) 4
def crossQList19 := queryPoints (activeFrames HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 19) 4
def lockQ19 (q : Vec) : Prop := q∈lockQList19
def crossQ19 (q : Vec) : Prop := q∈crossQList19

def lockSet19 := centersSet ((activeFrames HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 19).map Frame.c0)
def crossSet19 := centersSet ((activeFrames HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 19).map Frame.c0)

def lockR19 (i : Nat) : Bool :=
  i<lockFrames.size && lockSet19.contains lockFrames[i]!.c0
def crossR19 (i : Nat) : Bool :=
  i<crossFrames.size && crossSet19.contains crossFrames[i]!.c0

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem lock_row_guard19 : rowGuardCheck lockR19 lockQList19 lockFrames=true := by native_decide
theorem cross_row_guard19 : rowGuardCheck crossR19 crossQList19 crossFrames=true := by native_decide

theorem lockR19_in {i : Nat} (hr : lockR19 i=true) : i<lockFrames.size := by
  simp only [lockR19,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact hr.1
theorem crossR19_in {i : Nat} (hr : crossR19 i=true) : i<crossFrames.size := by
  simp only [crossR19,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact hr.1

theorem lock_step_match19 {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (h : ProtectedEmbed A lockFrames ts lockQ19) (hG : G.rows=(fromFrames ts).rows)
    :
    StepMatch (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts)
      HyperbolicBugma.LongLock.longGeometry G := by
  intro p d hp hd
  have hi:=lockR19_in hp
  obtain ⟨hc,hn⟩:=row_guard_sound lock_row_guard19 hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.actual_step lock_actual_rows hG hi hd hc hn

theorem cross_step_match19 {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (h : ProtectedEmbed A crossFrames ts crossQ19) (hG : G.rows=(fromFrames ts).rows)
    :
    StepMatch (fun q=>crossR19 q=true) (ProtectedEmbed.slot A crossFrames ts)
      HyperbolicBugma.CrossingTransport.crossingGeometry G := by
  intro p d hp hd
  have hi:=crossR19_in hp
  obtain ⟨hc,hn⟩:=row_guard_sound cross_row_guard19 hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.actual_step crossing_actual_rows hG hi hd hc hn

end HyperbolicBugma.GuardGeometry
