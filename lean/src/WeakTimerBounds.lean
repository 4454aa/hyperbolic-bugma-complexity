import WeakOuter
import ActionWireLift
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
open HyperbolicBugma.Physical
set_option maxHeartbeats 2000000

/-- Stuttering first returns are allowed in the lower projection, and
one exact safe action word per necessary wire suffices for the upper
bound. The normal goal attack is already unconditional. -/
theorem actual_timer_exponential_of_witness {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hsound : WeakOuterTransportSound n U) (hwire : ActionWireWitness n U) :
    ∃ s,initialTimerState n=some s ∧
    (∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤23788*2^n) ∧
    (∀ t k,t.status=1→Segments.Path (actualAction (timerInitialGeometry n)) s t k→3000*2^n≤k) := by
  obtain ⟨e,eh,v,vh,hgoal,h⟩:=initial_goal_labels n
  let d:=initCutData n hn e eh v vh hgoal
  have hi:=initCutData_exact hn hgoal h
  have ha:=initCutData_abs hn hgoal
  have hc:=initCutData_clean hn hgoal
  have hs:CleanTimerRelation n d.phys (.live (left n)):=⟨d,rfl,ha.symm,hc,rfl⟩
  have hs':TimerRelation n d.phys (.live (left n)):=⟨d,rfl,ha.symm,0,WPath.nil _⟩
  refine ⟨d.phys,hi,?_,?_⟩
  · obtain ⟨t,k,hwin,hp,hk⟩:=timer_upper hn (normal_wire_of_action_witness hn hU hwire) (normal_attack_all hn) hs
    exact ⟨t,k,hwin,hp,by omega⟩
  · exact fun t k ht hp=>timer_lower_weak hn hT hU hcheck hsingle hsound hs' ht hp
end HyperbolicBugma.GlobalTransport
