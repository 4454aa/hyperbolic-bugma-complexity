import GoalAttackLift
import TimerStepLaws2
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CarrierActions HyperbolicBugma.HaloTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
theorem timer_laws_all {n : Nat} (hn : 3≤n) : StepLaws (timerInitialGeometry n) := by
  obtain ⟨d,_,_,_⟩:=timer_initial_cut hn
  have h:=d.carrierActual hn
  have hb:=h.pBound
  rw [show d.phys.cells.size=(periodicAtlas n).rows.size from timerBoard_size _ _ _ _ _,periodic_rows_size] at hb
  exact timer_step_laws (by omega)
theorem normal_attack_all {n : Nat} (hn : 3≤n) : NormalAttackLift n :=
  normal_attack_of_laws hn (timer_laws_all hn)
end HyperbolicBugma.GlobalTransport
