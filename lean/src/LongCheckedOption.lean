import LongLockCore
namespace HyperbolicBugma.LongLock
set_option maxHeartbeats 100000
theorem checked_option {α : Type} [DecidableEq α] (b:Bool) (o:Option α) (xs:List α)
    (h: (!b && (match o with | none=>false | some t=>xs.any (fun k=>decide (k=t))))=true) : b=false ∧ ∃ t, o=some t ∧ t∈xs := by
  cases b with
  | true => simp at h
  | false =>
    cases o with
    | none => simp at h
    | some t =>
      simp only [Bool.not_false,Bool.true_and] at h
      obtain ⟨q,hq,hqt⟩ := List.any_eq_true.mp h
      have E : q=t := of_decide_eq_true hqt
      exact ⟨rfl,t,rfl,E ▸ hq⟩
end HyperbolicBugma.LongLock
