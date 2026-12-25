import GaugeOutsideSweep
import DirectionalAction
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep

theorem beginPushOutside_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {s t u : State} {q td : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g') (hsz : g.rows.size≤g'.rows.size)
    (hc : pushReadD D R g s none (g.rows.size+1) q td=true)
    (he : beginPush g' t (f q) (heading off q td)=some u) :
    Outside (imageRegion R f) t u := by
  have hq := read_root (pushReadD_old hc)
  have hid := related_id hm hq
  unfold beginPush at he
  rw [hid] at he
  by_cases hh : heart s.cells[q]!.id=true
  · simp only [hh,if_true] at he
    have hp:=push_checkedOff hf hm hstep hc hsz
    change pushPlan g' t (f q) (heading off q td) none=(pushPlan g s q td none).map (relabel f off) at hp
    rw [hp] at he
    cases hs : pushPlan g s q td none with
    | none=>simp [hs] at he
    | some ms=>
      simp [hs] at he
      subst u
      exact commit_preserves (mapped_movesIn (push_plan_support (pushReadD_old hc) hs))
  · have hh' : heart s.cells[q]!.id=false := by cases he : heart s.cells[q]!.id <;> simp_all
    simp [hh'] at he
    subst u
    exact OutsideBasic.refl _ _
end HyperbolicBugma.ReadAudit
