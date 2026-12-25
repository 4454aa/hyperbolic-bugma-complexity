import OutsideBasic
import SweepActual

namespace HyperbolicBugma.OutsideSweep
open HyperbolicBugma.Game HyperbolicBugma.SweepFrame HyperbolicBugma.OutsideBasic

def StableOutside (R : Nat→Prop) (s t : State) : Prop :=
  Outside R s t ∧ t.player=s.player

theorem stable_refl (R : Nat→Prop) (s : State) : StableOutside R s s :=
  ⟨OutsideBasic.refl R s,rfl⟩

theorem stable_trans {R : Nat→Prop} {s t u : State}
    (h : StableOutside R s t) (k : StableOutside R t u) :
    StableOutside R s u := ⟨OutsideBasic.trans h.1 k.1,k.2.trans h.2⟩

def entryAcc : ForInStep SweepAcc→SweepAcc
  | .done u=>u
  | .yield u=>u

/-- Each group is checked on its actual current board, including
    the effect of all earlier groups. No conditions are imposed on groups
    after an early stop. -/
def SweepSafe (R : Nat→Prop) (g : Geometry) (a : Nat) :
    List (List Event)→SweepAcc→Prop
  | [],_ => True
  | group::groups,r =>
    (∀ ev∈group,plansIn R g r.snd.snd.snd a ev) ∧
    match sweepEntry g a group r with
    | .done _=>True
    | .yield r'=>SweepSafe R g a groups r'

theorem entry_preserves {R : Nat→Prop} {g : Geometry} {a : Nat}
    {group : List Event} {r : SweepAcc}
    (hreg : ∀ ev∈group,plansIn R g r.snd.snd.snd a ev) :
    StableOutside R r.snd.snd.snd (entryAcc (sweepEntry g a group r)).snd.snd.snd := by
  cases group with
  | nil => exact stable_refl _ _
  | cons ev es =>
    cases hg : groupPush g r.snd.snd.snd (ev::es) a with
    | none =>
      simp [sweepEntry,hg,entryAcc,Id.run]
      exact stable_refl _ _
    | some z =>
      rcases z with ⟨s,ms⟩
      have h := group_preserves hreg hg
      have hp := group_player hg
      simp only [sweepEntry,List.head?_cons,hg,Id.run,bind,Pure.pure]
      split <;> exact ⟨h,hp⟩

theorem loop_preserves {R : Nat→Prop} {g : Geometry} {a : Nat}
    {groups : List (List Event)} {r : SweepAcc} (hs : SweepSafe R g a groups r) :
    StableOutside R r.snd.snd.snd (sweepLoop g a groups r).snd.snd.snd := by
  induction groups generalizing r with
  | nil => exact stable_refl _ _
  | cons group groups ih =>
    have h := entry_preserves (R:=R) (g:=g) (a:=a) (group:=group) (r:=r) hs.1
    simp only [sweepLoop]
    cases he : sweepEntry g a group r with
    | done u => simpa [he,entryAcc] using h
    | yield u =>
      have hs' : SweepSafe R g a groups u := by simpa [SweepSafe,he] using hs.2
      exact stable_trans (by simpa [he,entryAcc] using h) (ih hs')

theorem entry_tag {g : Geometry} {a : Nat}
    {group : List Event} {r : SweepAcc} :
    (entryAcc (sweepEntry g a group r)).fst=none ∨
      (entryAcc (sweepEntry g a group r)).fst=some none := by
  cases group with
  | nil => exact Or.inl rfl
  | cons ev es =>
    cases hg : groupPush g r.snd.snd.snd (ev::es) a with
    | none => simp [sweepEntry,hg,entryAcc,Id.run]
    | some z =>
      rcases z with ⟨s,ms⟩
      simp only [sweepEntry,List.head?_cons,hg,Id.run,bind,Pure.pure]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

theorem loop_tag {g : Geometry} {a : Nat} {groups : List (List Event)}
    {r : SweepAcc} (hr : r.fst=none ∨ r.fst=some none) :
    (sweepLoop g a groups r).fst=none ∨ (sweepLoop g a groups r).fst=some none := by
  induction groups generalizing r with
  | nil => exact hr
  | cons group groups ih =>
    have h := entry_tag (g:=g) (a:=a) (group:=group) (r:=r)
    simp only [sweepLoop]
    cases he : sweepEntry g a group r with
    | done u => simpa [he,entryAcc] using h
    | yield u => exact ih (by simpa [he,entryAcc] using h)

def initialAcc (s : State) : SweepAcc := ⟨none,[],[],s⟩

theorem sweep_preserves {R : Nat→Prop} {g : Geometry} {a b : Nat}
    {s t : State} {es : List Event} {ms : List Nat}
    (hs : SweepSafe R g a (eventGroups es) (initialAcc s))
    (h : sweepApply g s a b es=some (t,ms)) :
    StableOutside R s t := by
  rw [sweepApply_planned] at h
  unfold sweepPlanned at h
  have hr := loop_preserves hs
  have ht := loop_tag (g:=g) (a:=a) (groups:=eventGroups es) (r:=initialAcc s) (Or.inl rfl)
  change StableOutside R s (sweepLoop g a (eventGroups es) (initialAcc s)).snd.snd.snd at hr
  change (match (sweepLoop g a (eventGroups es) (initialAcc s)).fst with
    | some out=>out
    | none=>if (sweepLoop g a (eventGroups es) (initialAcc s)).snd.snd.snd.cells[b]!.id != 0
      then none
      else some ((sweepLoop g a (eventGroups es) (initialAcc s)).snd.snd.snd,
        (sweepLoop g a (eventGroups es) (initialAcc s)).snd.snd.fst))=some (t,ms) at h
  generalize he : sweepLoop g a (eventGroups es) (initialAcc s)=r at h hr ht
  rcases ht with h0|h0
  · simp only [h0] at h
    by_cases hne : r.snd.snd.snd.cells[b]!.id=0
    · simp [hne] at h
      rw [← h.1]
      exact hr
    · simp [hne] at h
  · simp [h0] at h

def movesCheck (R : Nat→Bool) (ms : List (Nat×Nat×Nat)) : Bool :=
  ms.all (fun m=>R m.1 && R m.2.1)

theorem movesCheck_sound {R : Nat→Bool} {ms : List (Nat×Nat×Nat)}
    (h : movesCheck R ms=true) : movesIn (fun q=>R q=true) ms := by
  intro m hm
  have h' := List.all_eq_true.mp h m hm
  simpa using h'

def planCheck (R : Nat→Bool) (g : Geometry) (s : State) (a : Nat) (ev : Event) : Bool :=
  match ev.cell,ev.port with
  | some q,some p =>
    match pushPlan g s q p (some a) with
    | none=>true
    | some ms=>movesCheck R ms
  | _,_=>true

theorem planCheck_sound {R : Nat→Bool} {g : Geometry} {s : State}
    {a : Nat} {ev : Event} (h : planCheck R g s a ev=true) :
    plansIn (fun q=>R q=true) g s a ev := by
  intro q p ms hq hp hm
  unfold planCheck at h
  rw [hq,hp] at h
  change (match pushPlan g s q p (some a) with | none=>true | some ms=>movesCheck R ms)=true at h
  rw [hm] at h
  exact movesCheck_sound h

def sweepCheck (R : Nat→Bool) (g : Geometry) (a : Nat) :
    List (List Event)→SweepAcc→Bool
  | [],_=>true
  | group::groups,r =>
    group.all (planCheck R g r.snd.snd.snd a) &&
    match sweepEntry g a group r with
    | .done _=>true
    | .yield r'=>sweepCheck R g a groups r'

theorem sweepCheck_sound {R : Nat→Bool} {g : Geometry} {a : Nat}
    {groups : List (List Event)} {r : SweepAcc}
    (h : sweepCheck R g a groups r=true) :
    SweepSafe (fun q=>R q=true) g a groups r := by
  induction groups generalizing r with
  | nil => trivial
  | cons group groups ih =>
    simp only [sweepCheck,Bool.and_eq_true] at h
    refine ⟨fun ev he=>planCheck_sound (List.all_eq_true.mp h.1 ev he),?_⟩
    cases he : sweepEntry g a group r with
    | done u => trivial
    | yield u => exact ih (by simpa [he] using h.2)

end HyperbolicBugma.OutsideSweep
