import GameRules

namespace HyperbolicBugma.EmptyScanLocal
open HyperbolicBugma.Game

/-- A failed scan reads only the initial cell: every farther object can
    be changed without altering its result. -/
theorem stopped_scan_invariant (s t : State) (xs : List (Nat×Nat))
    (c : Option Nat) (h : scanAux s xs c=[])
    (he : ∀ q∈xs.take 1, s.cells[q.1]! = t.cells[q.1]!) :
    scanAux t xs c=[] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨q,hd⟩
    have hq := he (q,hd) (by simp)
    change s.cells[q]! = t.cells[q]! at hq
    simp only [scanAux] at h ⊢
    rw [←hq]
    split at h
    · rename_i heq
      simp [heq]
    · simp at h

/-- The one-heart scan used by the exponent-family live carrier only
    depends on the first two forward cells, including its stop cell. -/
theorem one_heart_scan_invariant (s t : State) (xs : List (Nat×Nat))
    (q hd : Nat) (h : scanAux s xs none=[(q,hd,103)])
    (he : ∀ x∈xs.take 2, s.cells[x.1]! = t.cells[x.1]!) :
    scanAux t xs none=[(q,hd,103)] := by
  cases xs with
  | nil => simp [scanAux] at h
  | cons x xs =>
    rcases x with ⟨a,b⟩
    have hq := he (a,b) (by simp)
    change s.cells[a]! = t.cells[a]! at hq
    simp only [scanAux] at h ⊢
    rw [←hq]
    split at h
    · simp at h
    · rename_i hs
      simp only [hs,if_false]
      have hhead : a=q ∧ b=hd ∧ s.cells[a]!.id=103 := by
        simp only [List.cons.injEq,Prod.mk.injEq] at h
        exact h.1
      have htail : scanAux s xs (some 10)=[] := by
        have H := congrArg List.tail h
        simpa [hhead.2.2] using H
      have ht := stopped_scan_invariant s t xs (some 10) htail
        (fun y hy=> he y (by simp [hy]))
      rw [hhead.2.2]
      simp [ht,hhead.1,hhead.2.1]

end HyperbolicBugma.EmptyScanLocal
