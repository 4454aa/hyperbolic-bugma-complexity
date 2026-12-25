import CompactCombinedDefs
import GuardStepAudit19
import LongLockCore
import GaugeScan
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.GlobalGeometry

def allLocalDirections (_ _ : Nat) : Bool := true
def longLocalSweeps (_ _ _ k : Nat) : Bool := k==1 || k==2
def crossLocalSweeps (_ _ _ k : Nat) : Bool := k==1

/-- Strong audit for the real extended long-lock (not the compact
timer lock). All directions are geometry-protected by GuardStepAudit19;
side sweeps are the exact two canonical templates. -/
def longCombinedRoot (r : Stock) (i : Nat) (rev : Bool) : Bool :=
  match rootState r i rev with
  | none=>false
  | some root=>combinedAudit allLocalDirections longLocalSweeps lockR19 longGeometry root rev LongLock.isCut

def crossCombinedRoot (i : Nat) (rev : Bool) : Bool :=
  match initial i rev with
  | none=>false
  | some root=>combinedAudit allLocalDirections crossLocalSweeps crossR19 CrossingTransport.crossingGeometry root rev CrossingTheorems.isCut

theorem allDirectionMatchOff {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    (h : StepMatch (fun q=>R q=true) f g g') :
    DirectionMatchOff allLocalDirections (fun q=>R q=true) f (fun _=>0) g g' := by
  intro p d hp _ hd
  rw [show heading (fun _=>0) p d=d by simp [heading,Nat.mod_eq_of_lt hd],h p d hp hd]
  cases hs : step g p d with
  | none=>rfl
  | some z=>
    rcases z with ⟨q,th⟩
    have hth:=step_heading_lt hs
    simp [heading,Nat.mod_eq_of_lt hth]

end HyperbolicBugma.ReadAudit
