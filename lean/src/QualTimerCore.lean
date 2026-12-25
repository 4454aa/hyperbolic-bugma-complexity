import QualLower
import WorldWireUpper
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Actual initialized game with O(n) open cells and a shortest solution
of order Theta(2^n), from qualitative reachability certificates only. -/
theorem actual_timer_exponential_qual {n:Nat} (hn:3≤n) (hQ:QualAll) :
    (timerInitialGeometry n).rows.size=18171*n-12160 ∧
    ∃ s,initialTimerState n=some s ∧
      (∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤23788*2^n) ∧
      (∀ t k,t.status=1→Segments.Path (actualAction (timerInitialGeometry n)) s t k→2^n≤2*k) := by
  have hsize : (pFrames n).size=(periodicMap n).length:=by
    have he:=congrArg List.length (periodic_centers n)
    simpa [pFrames] using he
  refine ⟨?_,?_⟩
  · change (periodicAtlas n).rows.size=_
    rw [periodic_rows_size,hsize,map_length hn]
  · have H:=hQ 0 (by decide)
    have hExists:∃ T,periodicReference=some T:=by
      unfold qualBatch at H
      unfold periodicReference
      rw [buildNetwork_thin]
      cases he:buildThin (periodicAtlas 4) with
      | none=>simp [he] at H
      | some N=>exact ⟨_,rfl⟩
    obtain ⟨T,hT'⟩:=hExists
    obtain ⟨U,hU⟩:=actual_buildPeriodic_exists hn
    obtain ⟨s,hs,hu⟩:=actual_timer_upper_unconditional hn
    obtain ⟨e,eh,v,vh,hgoal,h⟩:=initial_goal_labels n
    let d:=initCutData n hn e eh v vh hgoal
    have hi:=initCutData_exact hn hgoal h
    have ha:=initCutData_abs hn hgoal
    have hs':TimerRelation n d.phys (.live (left n)):=⟨d,rfl,ha.symm,0,WPath.nil _⟩
    have heq:s=d.phys:=Option.some.inj (hs.symm.trans hi)
    subst s
    refine ⟨d.phys,hi,hu,?_⟩
    exact fun t k ht hp=>qual_timer_lower hn hT' hU hQ (qual_weak_outer_sound hn hT' hU hQ) hs' ht hp
end HyperbolicBugma.GlobalTransport
