import WorldWireUpperCore
import FastWorldBatchesVerified
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
theorem actual_timer_upper_unconditional {n : Nat} (hn : 3≤n) :
    ∃ s,initialTimerState n=some s ∧
    ∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤23788*2^n :=
  actual_timer_upper_world hn fastWorldBatchesVerified
end HyperbolicBugma.GlobalTransport
