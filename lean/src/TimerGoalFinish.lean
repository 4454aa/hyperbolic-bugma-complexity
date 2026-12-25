import TimerTransportProjection
import GoalAttack
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.GoalAttack
open HyperbolicBugma.WriteFrame
set_option maxHeartbeats 1000000
attribute [local irreducible] timerBoard timerInitialGeometry fixedObjects timerCarry goalObjects stockList

theorem timerBoard_goal_win {n p h a ah e eh v vh d td : Nat}
    {get : Nat→Seed} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (hd : d<4) (hstep : step (timerInitialGeometry n) p ((h+d)%4)=some (e,td)) :
    ∃ t,transition (timerInitialGeometry n)
          (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) d=.ok (some t) ∧
      t.status=1 ∧
      ∀ j<t.cells.size,j≠e→j≠v→j≠a→t.cells[j]! =
        (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)).cells[j]! := by
  let s:=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  have he : (e,11,eh)∈fixedObjects n get (goalObjects e eh v vh) := by simp [fixedObjects,goalObjects]
  have hv : (v,101,vh)∈fixedObjects n get (goalObjects e eh v vh) := by simp [fixedObjects,goalObjects]
  have Hc:=timerBoard_clean_carrier hg hG hf C
  obtain ⟨b,bh,C',G,hsz,hR⟩:=Hc
  have hep : e≠p := (hf _ he).1
  have hea : e≠a := (hf _ he).2
  have hvp : v≠p := (hf _ hv).1
  have hva : v≠a := (hf _ hv).2
  refine ⟨{attackedState s e v a ah with status:=1},goal_attack_win C G hd hstep hep hvp hea hva,rfl,?_⟩
  intro j hj hje hjv hja
  change (attackedState s e v a ah).cells[j]! = s.cells[j]!
  exact goal_attack_outside (by simpa [attackedState,clearedGoal,write_size,clear_size] using hj)
    (Ne.symm hje) (Ne.symm hjv) (Ne.symm hja)
end HyperbolicBugma.GlobalTransport
