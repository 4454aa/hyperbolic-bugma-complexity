import RestrictedFinish
import TransitionFrame
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.RestrictedFinish HyperbolicBugma.TransitionFrame
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem finish_live (g:Geometry) (s:State) (h:(finish g s).status=0) :
    (finish g s).cells[(finish g s).player]!.id=1 := by
  rw [finish_eq] at h ⊢
  unfold finishTail at h ⊢
  split at h
  · simp at h
  · rename_i he
    split at h
    · simp at h
    · rename_i hh
      split at h
      · simp at h
      · rename_i hh'
        simp only [if_neg he,if_neg hh,if_neg hh']
        exact Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr he) |> fun x => by
          simpa using x

theorem transition_live (g:Geometry) (s t:State) (d:Nat)
    (H:transition g s d=.ok (some t)) (ht:t.status=0) :
    t.cells[t.player]!.id=1 := by
  rw [transition_eq] at H
  unfold transitionSplit at H
  simp only [bind,Except.bind,Pure.pure,Except.pure] at H
  split at H
  · simp at H
  · split at H
    · rename_i q a he
      split at H
      · split at H
        · split at H
          · cases H
            exact finish_live _ _ ht
          · split at H
            · split at H
              · cases H
                exact finish_live _ _ ht
              · split at H
                · simp at H
                · cases H
                  exact finish_live _ _ ht
            · simp at H
        · simp at H
      · split at H
        · cases H
          exact finish_live _ _ ht
        · split at H
          · split at H
            · cases H
              exact finish_live _ _ ht
            · split at H
              · simp at H
              · cases H
                exact finish_live _ _ ht
          · simp at H
    · simp at H

end HyperbolicBugma.RawGauge
