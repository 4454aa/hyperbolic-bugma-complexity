import DirectionalReadAudit
import TransitionBridge
namespace HyperbolicBugma.DirectionalNoError
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame HyperbolicBugma.ReadAudit

/-- A successful direction checker excludes every real exception in the
actual legacy transition. No simulation or path length bound is used. -/
theorem tail_no_error {D:Nat→Nat→Bool} {Q:Nat→Nat→Nat→Nat→Bool} {R:Nat→Bool}
    {g:Geometry} {p h q td d:Nat} {stack:List (Nat×Nat×Nat)} {s:State}
    (H:tailReadD D Q R g p h q td d stack s=true) :
    ∃ t,afterPush g p h q td d stack s=.ok t := by
  unfold tailReadD at H
  unfold afterPush
  by_cases he:enemy s.cells[q]!.id=true
  · simp only [he,if_true]
    exact ⟨_,rfl⟩
  · have hf:enemy s.cells[q]!.id=false:=Bool.eq_false_iff.mpr he
    simp only [hf,Bool.false_eq_true,if_false] at H ⊢
    by_cases hz:s.cells[q]!.id=0
    · simp only [hz,BEq.beq,decide_true,if_true] at H ⊢
      by_cases hd:d=0
      · simp [hd,Pure.pure,Except.pure]
      · simp only [hd,BEq.beq,decide_false,Bool.false_eq_true,if_false,Bool.and_eq_true] at H ⊢
        let nh:=(td+4-d)%4
        let acc:CarryAcc:=⟨[],afterMove p q nh s⟩
        cases hc:carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) acc with
        | error err=> simp [nh,acc,hc] at H
        | ok r=>
          refine ⟨some (finish g r.2),?_⟩
          change (carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) acc).bind _=_
          rw [hc]
          rfl
    · simp [hz,Pure.pure,Except.pure]

theorem action_no_error {D:Nat→Nat→Bool} {Q:Nat→Nat→Nat→Nat→Bool} {R:Nat→Bool}
    {g:Geometry} {s:State} {d:Nat}
    (H:actionReadsD D Q R g s d=true) :
    ∃ t,transition g s d=.ok t := by
  rw [transition_mod]
  unfold transitionMod actionReadsD at *
  by_cases h:(s.status != 0 || decide (d≥4))=true
  · simp [h]
  · have hf:(s.status != 0 || decide (d≥4))=false:=Bool.eq_false_iff.mpr h
    simp only [hf,Bool.false_eq_true,if_false,Bool.and_eq_true] at H ⊢
    cases hs:step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>exact ⟨none,rfl⟩
    | some z=>
      obtain ⟨q,td⟩:=z
      simp only [hs,Bool.and_eq_true] at H
      cases hp:beginPush g s q td with
      | none=>exact ⟨none,by simp [hp]⟩
      | some a=>
        have ht:tailReadD D Q R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a=true:=by
          simpa only [hp] using H.2.2
        simpa only [hp] using tail_no_error ht
end HyperbolicBugma.DirectionalNoError
