import TransitionFrame
namespace HyperbolicBugma.SweepExtension
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

structure Extends (g h : Geometry) : Prop where
  rows : g.rows=h.rows
  someSweep : ∀ p d a k es, g.sweep p d a k=some es → h.sweep p d a k=some es

variable {g h : Geometry}
theorem step_eq (E : Extends g h) (p d : Nat) : step g p d=step h p d := by
  simp only [step,E.rows]

theorem rayAux_eq (E : Extends g h) (fuel p d : Nat) :
    rayAux g fuel p d=rayAux h fuel p d := by
  induction fuel generalizing p d with
  | zero => rfl
  | succ n ih =>
    simp only [rayAux,step_eq E]
    split
    · rfl
    · rw [ih]

theorem ray_eq (E : Extends g h) (p d : Nat) :
    ray g p d=ray h p d := by
  simp only [ray,E.rows,rayAux_eq E]

theorem scan_eq (E : Extends g h) (s : State) (p : Nat) :
    scan g s p=scan h s p := by simp only [scan,ray_eq E]

theorem damage_eq (E : Extends g h) (s : State) (p : Nat) :
    damage g s p=damage h s p := by simp only [damage,scan_eq E]

theorem finish_eq (E : Extends g h) (s : State) :
    finish g s=finish h s := by simp only [finish,scan_eq E]

theorem pushPlanAux_eq (E : Extends g h) (s : State) (protect : Option Nat) (fuel p d : Nat) :
    pushPlanAux g s protect fuel p d=pushPlanAux h s protect fuel p d := by
  induction fuel generalizing p d with
  | zero => rfl
  | succ n ih =>
    simp only [pushPlanAux,step_eq E]
    simp only [ih]

theorem pushPlan_eq (E : Extends g h) (s : State) (p d : Nat) (protect : Option Nat) :
    pushPlan g s p d protect=pushPlan h s p d protect := by
  simp only [pushPlan,E.rows,pushPlanAux_eq E]

theorem groupPush_eq (E : Extends g h) (s : State) (es : List Event) (p : Nat) :
    groupPush g s es p=groupPush h s es p := by
  simp only [groupPush,pushPlan_eq E]

theorem sweepApply_eq (E : Extends g h) (s : State) (a b : Nat) (es : List Event) :
    sweepApply g s a b es=sweepApply h s a b es := by
  simp only [sweepApply,groupPush_eq E]

theorem carryComplete_eq (E : Extends g h) (stack : List (Nat×Nat×Nat)) (k : Nat)
    (r : CarryAcc) (a b bh id : Nat) (es : List Event) :
    carryComplete g stack k r a b bh id es=carryComplete h stack k r a b bh id es := by
  simp only [carryComplete,sweepApply_eq E,scan_eq E]

theorem entry_ok (E : Extends g h) (p port a d : Nat) (stack : List (Nat×Nat×Nat))
    (targets : List (Nat×Nat)) (k : Nat) (r : CarryAcc) (x : ForInStep CarryAcc)
    (H : carryEntry g p port a d stack targets k r=.ok x) :
    carryEntry h p port a d stack targets k r=.ok x := by
  unfold carryEntry at H ⊢
  cases ht:targets[k]? with
  | none => simpa [ht] using H
  | some t =>
    rcases t with ⟨b,bh⟩
    simp only [ht] at H ⊢
    split at H
    · rename_i hc
      simpa [hc] using H
    · rename_i hc
      simp only [if_neg hc]
      split at H
      · rename_i hd
        simpa [hd,step_eq E,carryComplete_eq E] using H
      · rename_i hd
        simp only [if_neg hd]
        cases hs:g.sweep p port a (k+1) with
        | none => simp [hs] at H
        | some es =>
          rw [E.someSweep _ _ _ _ _ hs]
          simpa [hs,carryComplete_eq E] using H

theorem loop_ok (E : Extends g h) (p port a d : Nat) (stack : List (Nat×Nat×Nat))
    (targets : List (Nat×Nat)) (ks : List Nat) (r z : CarryAcc)
    (H : carryLoop g p port a d stack targets ks r=.ok z) :
    carryLoop h p port a d stack targets ks r=.ok z := by
  induction ks generalizing r with
  | nil => exact H
  | cons k ks ih =>
    simp only [carryLoop] at H ⊢
    cases he:carryEntry g p port a d stack targets k r with
    | error e => simp [he,bind,Except.bind] at H
    | ok x =>
      have he' := entry_ok E p port a d stack targets k r x he
      simp only [he,he',bind,Except.bind] at H ⊢
      cases x with
      | done r' => exact H
      | yield r' => exact ih r' H
end HyperbolicBugma.SweepExtension
namespace HyperbolicBugma.SweepExtension
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame

theorem transition_ok {g h : Geometry} (E : Extends g h) (s : State) (d : Nat)
    (x : Option State) (H : transition g s d=.ok x) :
    transition h s d=.ok x := by
  rw [transition_eq] at H ⊢
  simp only [transitionSplit, step_eq E,scan_eq E,pushPlan_eq E,damage_eq E,finish_eq E,ray_eq E] at H ⊢
  split at H
  · rename_i hc
    simpa [hc] using H
  · rename_i hc
    simp only [if_neg hc]
    split at H
    · rename_i q td hp
      try simp only [hp]
      split at H
      · rename_i hh
        try simp only [hh,if_true]
        split at H
        · rename_i moves hm
          simp only [hm,bind,Except.bind,Pure.pure,Except.pure] at H ⊢
          split at H
          · rename_i he
            simpa [he] using H
          · rename_i he
            simp only [if_neg he]
            split at H
            · rename_i hz
              simp only [hz,if_true] at H ⊢
              split at H
              · rename_i hd
                simpa [hd] using H
              · rename_i hd
                simp only [if_neg hd]
                try simp only [bind,Except.bind] at H ⊢
                split at H
                · rename_i e hloop
                  simp at H
                · rename_i z hloop
                  have hloop' := loop_ok E _ _ _ _ _ _ _ _ z hloop
                  simp [hloop',bind,Except.bind] at *
                  exact H
            · rename_i hz
              simpa [hz] using H
        · rename_i hm
          simpa [hm] using H
      · rename_i hh
        simp only [if_neg hh,bind,Except.bind,Pure.pure,Except.pure] at H ⊢
        split at H
        · rename_i he
          simpa [he] using H
        · rename_i he
          simp only [if_neg he]
          split at H
          · rename_i hz
            simp only [hz,if_true] at H ⊢
            split at H
            · rename_i hd
              simpa [hd] using H
            · rename_i hd
              simp only [if_neg hd]
              try simp only [bind,Except.bind] at H ⊢
              split at H
              · rename_i e hloop
                simp at H
              · rename_i z hloop
                have hloop' := loop_ok E _ _ _ _ _ _ _ _ z hloop
                simp [hloop',bind,Except.bind] at *
                exact H
          · rename_i hz
            simpa [hz] using H
    · rename_i hp
      simpa [hp] using H

end HyperbolicBugma.SweepExtension
