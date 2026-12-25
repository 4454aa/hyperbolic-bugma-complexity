import GroupBound
namespace HyperbolicBugma.GroupActualBound
open HyperbolicBugma.FullRules HyperbolicBugma.FullState HyperbolicBugma.GroupBound

abbrev RawPlan (n : Nat) := MProd (List (Fin n)) (MProd (List (Push n)) (List (Fin n)))
abbrev RawAcc (n : Nat) := MProd (Option (Option (State n × List (Fin n)))) (RawPlan n)

def rawEntry {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) (ev : Event n)
    (a : RawAcc n) : ForInStep (RawAcc n) := Id.run do
  let moved := a.2.1
  let planned := a.2.2.1
  let touched := a.2.2.2
  if ev.cell==some p then return .yield ⟨none,moved,planned,touched⟩
  let some q := ev.cell | return .done ⟨some none,moved,planned,touched⟩
  let id := idAt s q
  if id==0 then return .yield ⟨none,moved,planned,touched⟩
  if !heart id then return .done ⟨some none,moved,planned,touched⟩
  let some port := ev.port | return .done ⟨some none,moved,planned,touched⟩
  let some moves := pushPlan g s q port (some p) | return .done ⟨some none,moved,planned,touched⟩
  let cs := moves.flatMap (fun (q,r,_) => [q,r])
  if cs.any (fun q => touched.contains q) then return .done ⟨some none,moved,planned,touched⟩
  return .yield ⟨none,moved++moves.map Prod.fst,planned++moves.reverse,touched++cs⟩

def rawLoop {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) :
    List (Event n) → RawAcc n → RawAcc n
  | [],a => a
  | e::es,a =>
    match rawEntry g s p e a with
    | .done b => b
    | .yield b => rawLoop g s p es b

theorem rawLoop_eq {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (es : List (Event n)) (a : RawAcc n) :
    forIn (m:=Id) es a (rawEntry g s p)=rawLoop g s p es a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.forIn_cons,rawLoop]
    cases h : rawEntry g s p e a with
    | done b => rfl
    | yield b => exact ih b

def summary {n : Nat} (a : RawAcc n) : PlanAcc n :=
  ⟨a.1.isSome,a.2.2.1,a.2.2.2,a.2.1⟩

def summaryStep {n : Nat} : ForInStep (RawAcc n) → ForInStep (PlanAcc n)
  | .done a => .done (summary a)
  | .yield a => .yield (summary a)

theorem entry_eq {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) (ev : Event n)
    (a : RawAcc n) (ha : a.1=none) :
    summaryStep (rawEntry g s p ev a)=planEntry g s p ev (summary a) := by
  unfold rawEntry planEntry
  simp only [Id.run,bind,Pure.pure]
  split
  · cases a <;> simp_all [summaryStep,summary]
  · cases hc : ev.cell with
    | none => simp [hc,summaryStep,summary]
    | some q =>
      simp only [hc]
      split
      · cases a <;> simp_all [summaryStep,summary]
      · split
        · simp [summaryStep,summary]
        · cases hp : ev.port with
          | none => simp [hp,summaryStep,summary]
          | some port =>
            simp only [hp]
            cases hm : pushPlan g s q port (some p) with
            | none => simp [hm,summaryStep,summary]
            | some moves =>
              simp only [hm,summary]
              split <;> rfl

theorem yielding_nofail {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) (ev : Event n)
    {a b : RawAcc n} (h : rawEntry g s p ev a = .yield b) : b.1=none := by
  unfold rawEntry at h
  simp only [Id.run,bind,Pure.pure] at h
  split at h
  · cases h; rfl
  · cases hc : ev.cell with
    | none => simp [hc] at h
    | some q =>
      simp only [hc] at h
      split at h
      · cases h; rfl
      · split at h
        · contradiction
        · cases hp : ev.port with
          | none => simp [hp] at h
          | some port =>
            simp only [hp] at h
            cases hm : pushPlan g s q port (some p) with
            | none => simp [hm] at h
            | some moves =>
              simp only [hm] at h
              split at h
              · contradiction
              · cases h; rfl

theorem loop_summary {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (es : List (Event n)) (a : RawAcc n) (ha : a.1=none) :
    summary (rawLoop g s p es a)=planLoop g s p es (summary a) := by
  induction es generalizing a with
  | nil => rfl
  | cons ev es ih =>
    have h := entry_eq g s p ev a ha
    unfold rawLoop planLoop
    cases he : rawEntry g s p ev a with
    | done b =>
      simp only [he,summaryStep] at h
      rw [←h]
    | yield b =>
      simp only [he,summaryStep] at h
      rw [←h]
      exact ih b (yielding_nofail g s p ev he)

def rawResult {n : Nat} : ForInStep (RawAcc n) → RawAcc n
  | .done b => b | .yield b => b

theorem rawEntry_no_success {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (ev : Event n) (a : RawAcc n) :
    (rawResult (rawEntry g s p ev a)).1=none ∨
    (rawResult (rawEntry g s p ev a)).1=some none := by
  unfold rawEntry
  simp only [Id.run,bind,Pure.pure]
  split
  · exact Or.inl rfl
  · cases hc : ev.cell with
    | none => exact Or.inr rfl
    | some q =>
      simp only [hc]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · cases hp : ev.port with
          | none => exact Or.inr rfl
          | some port =>
            simp only [hp]
            cases hm : pushPlan g s q port (some p) with
            | none => exact Or.inr rfl
            | some moves =>
              simp only [hm]
              split
              · exact Or.inr rfl
              · exact Or.inl rfl

theorem rawLoop_no_success {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (es : List (Event n)) (a : RawAcc n) (ha : a.1=none ∨ a.1=some none) :
    (rawLoop g s p es a).1=none ∨ (rawLoop g s p es a).1=some none := by
  induction es generalizing a with
  | nil => exact ha
  | cons ev es ih =>
    have h := rawEntry_no_success g s p ev a
    unfold rawLoop
    cases he : rawEntry g s p ev a with
    | done b => exact (by simpa [he,rawResult] using h)
    | yield b => exact ih b (by simpa [he,rawResult] using h)

theorem groupPush_eq_planned {n : Nat} (g : Geometry n) (s : State n)
    (es : List (Event n)) (p : Fin n) :
    groupPush g s es p=plannedGroup g s es p := by
  unfold groupPush plannedGroup
  simp only [Id.run,bind,Pure.pure]
  let a := forIn (m:=Id) es (⟨none,[],[],[]⟩ : RawAcc n) (rawEntry g s p)
  change (match a.1 with
    | none => some (forIn (m:=Id) a.snd.snd.fst s (fun (q,r,h) t => .yield (clear (writeId t r (idAt t q) h) q)),a.snd.fst)
    | some out => out) = _
  have h := loop_summary g s p es (⟨none,[],[],[]⟩ : RawAcc n) rfl
  rw [← rawLoop_eq] at h
  change summary a=planLoop g s p es ⟨false,[],[],[]⟩ at h
  rw [←h]
  have H := rawLoop_no_success g s p es (⟨none,[],[],[]⟩ : RawAcc n) (Or.inl rfl)
  rw [←rawLoop_eq] at H
  change a.1=none ∨ a.1=some none at H
  rcases H with he|he <;> simp [summary,he]

theorem actualGroup_moved_bound {n : Nat} (g : Geometry n) (s : State n)
    (es : List (Event n)) (p : Fin n) {t : State n} {ms : List (Fin n)}
    (h : groupPush g s es p=some (t,ms)) :
    ms.length≤es.length*(n+1) := by
  rw [groupPush_eq_planned] at h
  exact plannedGroup_moved_bound g s es p h
end HyperbolicBugma.GroupActualBound
