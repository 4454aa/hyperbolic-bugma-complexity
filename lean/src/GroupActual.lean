import SweepFrame
import DamageFrame
namespace HyperbolicBugma.SweepFrame
open HyperbolicBugma.Game
open HyperbolicBugma.WriteFrame
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.DamageFrame (related)

theorem groupPush_planned (g : Geometry) (s : State) (es : List Event) (p : Nat) :
    groupPush g s es p=groupPlanned g s es p := by
  unfold groupPush groupPlanned
  rw [← planLoop_eq]
  simp only [Id.run, bind, Pure.pure]
  -- Convert the actual loop callback by definitional reduction.
  let loop := forIn (m:=Id) es (⟨none,[],[],[]⟩ : Acc) (planEntry g s p)
  change (match loop.fst with
    | none => some (forIn (m:=Id) loop.snd.snd.fst s (fun m s => .yield (applyMove s m)),loop.snd.fst)
    | some out => out) = _
  simp only [commitLoop_eq,loop]
  cases (forIn (m:=Id) es (⟨none,[],[],[]⟩ : Acc) (planEntry g s p)).fst <;> rfl

def movesIn (R : Nat→Prop) (ms : List (Nat×Nat×Nat)) : Prop :=
  ∀ m∈ms, R m.1 ∧ R m.2.1

def plansIn (R : Nat→Prop) (g : Geometry) (s : State) (p : Nat) (ev : Event) : Prop :=
  ∀ q port ms, ev.cell=some q → ev.port=some port →
    pushPlan g s q port (some p)=some ms → movesIn R ms

def stepAcc : ForInStep Acc → Acc
  | .done a => a
  | .yield a => a

theorem entry_in {R : Nat→Prop} {g : Geometry} {s : State} {p : Nat} {ev : Event}
    (he : plansIn R g s p ev) (a : Acc) (ha : movesIn R a.2.2.1) :
    movesIn R (stepAcc (planEntry g s p ev a)).2.2.1 := by
  unfold planEntry
  simp only [Id.run,bind,Pure.pure]
  split
  · exact ha
  · cases hc : ev.cell with
    | none => simp [hc,stepAcc]; exact ha
    | some q =>
      simp only [hc]
      split
      · exact ha
      · split
        · exact ha
        · cases hp : ev.port with
          | none => simp [hp,stepAcc]; exact ha
          | some port =>
            simp only [hp]
            cases hm : pushPlan g s q port (some p) with
            | none => simp [hm,stepAcc]; exact ha
            | some ms =>
              simp only [hm]
              split
              · exact ha
              · intro m hmem
                simp only [stepAcc,MProd.snd,MProd.fst,List.mem_append,List.mem_reverse] at hmem
                rcases hmem with h | h
                · exact ha m h
                · exact he q port ms hc hp hm m h

theorem loop_in {R : Nat→Prop} {g : Geometry} {s : State} {p : Nat} {es : List Event}
    (he : ∀ ev∈es, plansIn R g s p ev) (a : Acc) (ha : movesIn R a.2.2.1) :
    movesIn R (planLoop g s p es a).2.2.1 := by
  induction es generalizing a with
  | nil => exact ha
  | cons ev es ih =>
    have hx := entry_in (he ev (by simp)) a ha
    simp only [planLoop]
    cases hh : planEntry g s p ev a with
    | done b => simpa [hh,stepAcc] using hx
    | yield b =>
      exact ih (fun e h => he e (by simp [h])) b (by simpa [hh,stepAcc] using hx)

theorem fold_player (s : State) (ms : List (Nat×Nat×Nat)) : (ms.foldl applyMove s).player=s.player := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons,ih]
    rcases m with ⟨a,b,h⟩
    rfl

theorem fold_status (s : State) (ms : List (Nat×Nat×Nat)) : (ms.foldl applyMove s).status=s.status := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons,ih]
    rcases m with ⟨a,b,h⟩
    rfl

def groupRelated (R : Nat→Prop) (f off : Nat→Nat) :
    Option (State×List Nat) → Option (State×List Nat) → Prop
  | none,none => True
  | some (s,ms),some (t,ns) => related R f off s t ∧ ns=ms.map f
  | _,_ => False

theorem entry_no_success (g : Geometry) (s : State) (p : Nat) (ev : Event) (a : Acc) :
    (stepAcc (planEntry g s p ev a)).1=none ∨
    (stepAcc (planEntry g s p ev a)).1=some none := by
  unfold planEntry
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
            | some ms =>
              simp only [hm]
              split
              · exact Or.inr rfl
              · exact Or.inl rfl

theorem loop_no_success (g : Geometry) (s : State) (p : Nat) (es : List Event) (a : Acc)
    (ha : a.1=none ∨ a.1=some none) :
    (planLoop g s p es a).1=none ∨ (planLoop g s p es a).1=some none := by
  induction es generalizing a with
  | nil => exact ha
  | cons ev es ih =>
    have he := entry_no_success g s p ev a
    simp only [planLoop]
    cases hh : planEntry g s p ev a with
    | done b => simpa [hh,stepAcc] using he
    | yield b => exact ih b (by simpa [hh,stepAcc] using he)

theorem group_commutes {R : Nat→Prop} {g g' : Geometry} {s t : State}
    {f off : Nat→Nat} {p : Nat} {es : List Event}
    (hm : related R f off s t) (hf : ∀ a b, f a=f b → a=b)
    (he : ∀ ev∈es,localPlanAgreement g g' s t f off p ev)
    (hr : ∀ ev∈es,plansIn R g s p ev) :
    groupRelated R f off (groupPush g s es p)
      (groupPush g' t (es.map (mapEvent f off)) (f p)) := by
  rw [groupPush_planned,groupPush_planned]
  unfold groupPlanned
  let a : Acc := ⟨none,[],[],[]⟩
  have hx : mapAcc f off a=a := rfl
  have hl := planLoop_commutes hf he a
  rw [hx] at hl
  change groupRelated R f off
    (match (planLoop g s p es a).1 with
    | some out => out
    | none => some ((planLoop g s p es a).2.2.1.foldl applyMove s,(planLoop g s p es a).2.1))
    (match (planLoop g' t (f p) (es.map (mapEvent f off)) a).1 with
    | some out => out
    | none => some ((planLoop g' t (f p) (es.map (mapEvent f off)) a).2.2.1.foldl applyMove t,
                    (planLoop g' t (f p) (es.map (mapEvent f off)) a).2.1))
  rw [hl]
  have hi : injectOn R f := fun _ _ h => hf _ _ h
  have hreg : movesIn R (planLoop g s p es a).2.2.1 := loop_in hr a (by simp [a,movesIn])
  have hgood := loop_no_success g s p es a (Or.inl rfl)
  generalize hab : planLoop g s p es a = b at hreg hgood ⊢
  -- A planner can only return failure or the accumulated disjoint plans.
  -- The accumulator's early return never carries a successful state.
  rcases hgood with hn | hn
  · simp only [mapAcc,hn,groupRelated]
    refine ⟨⟨fold_commutes hm.1 hi hreg,?_,?_⟩,True.intro⟩
    · rw [fold_player,fold_player,hm.2.1]
    · rw [fold_status,fold_status,hm.2.2]
  · simp [mapAcc,hn,groupRelated]
end HyperbolicBugma.SweepFrame

