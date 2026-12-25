import TimerUpperInterface
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
open HyperbolicBugma.Physical
set_option maxHeartbeats 1000000

/-- The genuinely initialized original timer has exponential shortest
successful input length once the three indicated outer-transport
obligations hold. The lock semantics, exact inventory, initialization,
and weighted recursion are proved, not assumed. -/
theorem actual_timer_exponential_of_transport {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hsound : OuterTransportSound n U) (hwire : NormalWireLifts n) (hattack : NormalAttackLift n) :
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
  · obtain ⟨t,k,hwin,hp,hk⟩:=timer_upper hn hwire hattack hs
    exact ⟨t,k,hwin,hp,by omega⟩
  · exact fun t k ht hp=>timer_lower hn hT hU hcheck hsingle hsound hs' ht hp
end HyperbolicBugma.GlobalTransport
