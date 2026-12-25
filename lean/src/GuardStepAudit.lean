import GuardMembership
import ProtectedRows
import GuardedScan
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GuardedScan

def lockQList := queryPoints (activeFrames HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 18) 4
def crossQList := queryPoints (activeFrames HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 18) 4
def lockQ (q : Vec) : Prop := q∈lockQList
def crossQ (q : Vec) : Prop := q∈crossQList

def lockSet := centersSet ((activeFrames HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 18).map Frame.c0)
def crossSet := centersSet ((activeFrames HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 18).map Frame.c0)

def lockR (i : Nat) : Bool :=
  i<lockFrames.size && lockSet.contains lockFrames[i]!.c0
def crossR (i : Nat) : Bool :=
  i<crossFrames.size && crossSet.contains crossFrames[i]!.c0

/-- All rows supported by a finite read region have their complete
    local chart within the checked protected geometry query set. -/
def rowGuardCheck (R : Nat→Bool) (qs : List Vec) (fs : Array Frame) : Bool :=
  let ix:=centersSet qs
  (List.range fs.size).all fun i=>!R i ||
    (ix.contains fs[i]!.c0 && (neighborsOf fs[i]!).all (fun x=>ix.contains x))

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem lock_row_guard : rowGuardCheck lockR lockQList lockFrames=true := by native_decide
theorem cross_row_guard : rowGuardCheck crossR crossQList crossFrames=true := by native_decide

theorem row_guard_sound {R : Nat→Bool} {qs : List Vec} {fs : Array Frame}
    (h : rowGuardCheck R qs fs=true) {i : Nat} (hi : i<fs.size) (hr : R i=true)
    (hmem : ∀ x,(centersSet qs).contains x=true→x∈qs) :
    fs[i]!.c0∈qs ∧ ∀ x∈neighborsOf fs[i]!,x∈qs := by
  have hh:=List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [hr,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  exact ⟨hmem _ hh.1,fun x hx=>hmem x (List.all_eq_true.mp hh.2 x hx)⟩

theorem lockR_in {i : Nat} (hr : lockR i=true) : i<lockFrames.size := by
  simp only [lockR,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact hr.1
theorem crossR_in {i : Nat} (hr : crossR i=true) : i<crossFrames.size := by
  simp only [crossR,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact hr.1

theorem lock_step_match {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (h : ProtectedEmbed A lockFrames ts lockQ) (hG : G.rows=(fromFrames ts).rows)
    :
    StepMatch (fun q=>lockR q=true) (ProtectedEmbed.slot A lockFrames ts)
      HyperbolicBugma.LongLock.longGeometry G := by
  intro p d hp hd
  have hi:=lockR_in hp
  obtain ⟨hc,hn⟩:=row_guard_sound lock_row_guard hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.actual_step lock_actual_rows hG hi hd hc hn

theorem cross_step_match {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (h : ProtectedEmbed A crossFrames ts crossQ) (hG : G.rows=(fromFrames ts).rows)
    :
    StepMatch (fun q=>crossR q=true) (ProtectedEmbed.slot A crossFrames ts)
      HyperbolicBugma.CrossingTransport.crossingGeometry G := by
  intro p d hp hd
  have hi:=crossR_in hp
  obtain ⟨hc,hn⟩:=row_guard_sound cross_row_guard hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.actual_step crossing_actual_rows hG hi hd hc hn

end HyperbolicBugma.GuardGeometry
