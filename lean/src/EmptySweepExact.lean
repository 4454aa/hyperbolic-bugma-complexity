import SweepActual

namespace HyperbolicBugma.EmptySweepExact
open HyperbolicBugma.Game HyperbolicBugma.SweepFrame

/-- In a one-heart transport query the moving heart is protected.
Every actual contact except that cell is either empty, a wall, or a
non-pushable object. The wall and non-pushable cases are rejected. -/
def safeEvent (s : State) (a : Nat) (ev : Event) : Bool :=
  match ev.cell with
  | none=>false
  | some q=>q==a || s.cells[q]!.id==0

def noOtherHeart (s : State) (a : Nat) (ev : Event) : Prop :=
  ∀ q, ev.cell=some q → q≠a → heart s.cells[q]!.id=false

def planZero : Acc := ⟨none,[],[],[]⟩
def planFail : Acc := ⟨some none,[],[],[]⟩

theorem planEntry_empty (g : Geometry) (s : State) (a : Nat) (ev : Event)
    (h : noOtherHeart s a ev) :
    planEntry g s a ev planZero =
      if safeEvent s a ev then .yield planZero else .done planFail := by
  cases he : ev.cell with
  | none=>simp [planEntry,he,planZero,planFail,safeEvent,Id.run,bind,Pure.pure]
  | some q=>
    by_cases hqa : q=a
    · subst q
      simp [planEntry,he,planZero,safeEvent,Id.run,bind,Pure.pure]
    · have hh := h q he hqa
      by_cases hz : s.cells[q]!.id=0
      · simp [planEntry,he,hqa,hz,planZero,safeEvent,Id.run,bind,Pure.pure]
      · simp [planEntry,he,hqa,hz,hh,planZero,planFail,safeEvent,Id.run,bind,Pure.pure]

theorem planLoop_empty (g : Geometry) (s : State) (a : Nat) (es : List Event)
    (h : ∀ ev∈es,noOtherHeart s a ev) :
    planLoop g s a es planZero =
      if es.all (safeEvent s a) then planZero else planFail := by
  induction es with
  | nil=>rfl
  | cons ev es ih=>
    simp only [planLoop,List.all_cons]
    rw [planEntry_empty g s a ev (h ev (by simp))]
    by_cases he : safeEvent s a ev=true
    · simpa [he] using ih (fun e he=>h e (by simp [he]))
    · simp [he]

theorem group_empty (g : Geometry) (s : State) (a : Nat) (es : List Event)
    (h : ∀ ev∈es,noOtherHeart s a ev) :
    groupPush g s es a = if es.all (safeEvent s a) then some (s,[]) else none := by
  rw [groupPush_planned]
  unfold groupPlanned
  change (match (planLoop g s a es planZero).fst with
      | some out=>out
      | none=>some ((planLoop g s a es planZero).snd.snd.fst.foldl HyperbolicBugma.WriteFrame.applyMove s,
        (planLoop g s a es planZero).snd.fst))=_
  rw [planLoop_empty g s a es h]
  by_cases hs : es.all (safeEvent s a)=true <;> simp [hs,planZero,planFail]

theorem safe_unoccupied (s : State) (a : Nat) (ev : Event)
    (h : safeEvent s a ev=true) : occupied s a ev=false := by
  cases he : ev.cell with
  | none=>simp [safeEvent,he] at h
  | some q=>
    simp [safeEvent,he] at h
    rcases h with h|h <;> simp [occupied,he,h]

theorem safe_filter (s : State) (a : Nat) (es : List Event)
    (p : Event→Bool) (h : es.all (safeEvent s a)=true) :
    (es.filter p).all (safeEvent s a)=true := by
  apply List.all_eq_true.mpr
  intro e he
  exact List.all_eq_true.mp h e (List.mem_filter.mp he).1

theorem safe_no_occupied (s : State) (a : Nat) (es : List Event)
    (h : es.all (safeEvent s a)=true) : es.any (occupied s a)=false := by
  rw [List.any_eq_false]
  intro e he
  simpa [safe_unoccupied s a e (List.all_eq_true.mp h e he)]

def sweepZero (s : State) (active : List Event) : SweepAcc := ⟨none,active,[],s⟩
def sweepFail (s : State) (active : List Event) : SweepAcc := ⟨some none,active,[],s⟩

theorem sweepEntry_empty (g : Geometry) (s : State) (a : Nat) (active group : List Event)
    (ha : active.all (safeEvent s a)=true)
    (hn : ∀ ev∈group,noOtherHeart s a ev) :
    sweepEntry g a group (sweepZero s active)=
    if group.all (safeEvent s a) then
      .yield (sweepZero s (match group.head? with
      | none=>active
      | some e=>active.filter (fun (v : Event)=>v.rankEnd≥e.rank)++group))
    else .done (sweepFail s active) := by
  cases group with
  | nil=>rfl
  | cons e es=>
    have hg := group_empty g s a (e::es) hn
    simp only [sweepEntry,List.head?_cons,sweepZero,sweepFail,Id.run,bind,Pure.pure]
    rw [hg]
    by_cases hs : (e::es).all (safeEvent s a)=true
    · have hf := safe_filter s a active (fun (v : Event)=>v.rankEnd≥e.rank) ha
      have hsafe : (active.filter (fun (v : Event)=>v.rankEnd≥e.rank)++e::es).all (safeEvent s a)=true := by
        rw [List.all_append,hf,hs]; rfl
      have ho := safe_no_occupied s a _ hsafe
      simp [hs,ho]
    · simp [hs]

/-- The complete sweep either fails or leaves the board unchanged:
no contact can push anything other than its protected heart. -/
theorem sweepLoop_empty (g : Geometry) (s : State) (a : Nat)
    (active : List Event) (gs : List (List Event))
    (ha : active.all (safeEvent s a)=true)
    (hn : ∀ group∈gs,∀ ev∈group,noOtherHeart s a ev) :
    ∃ tail, (sweepLoop g a gs (sweepZero s active))=
      if gs.all (fun group=>group.all (safeEvent s a)) then sweepZero s tail
      else sweepFail s tail := by
  induction gs generalizing active with
  | nil=>exact ⟨active,rfl⟩
  | cons group gs ih=>
    simp only [sweepLoop,List.all_cons]
    rw [sweepEntry_empty g s a active group ha (hn group (by simp))]
    by_cases hs : group.all (safeEvent s a)=true
    ·
      let next := match group.head? with | none=>active | some e=>active.filter (fun (v : Event)=>v.rankEnd≥e.rank)++group
      have hnext : next.all (safeEvent s a)=true := by
        unfold next
        cases group with
        | nil=>exact ha
        | cons e es=>
          simp only [List.head?_cons,List.all_append]
          rw [safe_filter s a active (fun (v : Event)=>v.rankEnd≥e.rank) ha,hs]
          rfl
      obtain ⟨tail,ht⟩ := ih next hnext (fun g hg=>hn g (by simp [hg]))
      exact ⟨tail,by simpa [hs,next] using ht⟩
    · exact ⟨active,by simp [hs]⟩

theorem all_group_entry (p : Event→Bool) (gs : List (List Event)) (ev : Event) :
    (pushGroupEntry gs ev).all (fun group=>group.all p) =
      (gs.all (fun group=>group.all p) && p ev) := by
  cases gs with
  | nil=>simp [pushGroupEntry]
  | cons g gs=>
    cases g with
    | nil=>simp [pushGroupEntry,Bool.and_comm]
    | cons a as=>
      change (if a.rank==ev.rank then (ev::a::as)::gs else [ev]::(a::as)::gs).all (fun group=>group.all p)=_
      simp only [List.all_cons]
      by_cases h : a.rank==ev.rank
      · simp only [h,if_true,List.all_cons]
        ac_rfl
      · simp only [h,Bool.false_eq_true,if_false,List.all_cons,List.all_nil,Bool.and_true]
        ac_rfl

theorem all_group_fold (p : Event→Bool) (gs : List (List Event)) (es : List Event) :
    (es.foldl pushGroupEntry gs).all (fun group=>group.all p)=
      (gs.all (fun group=>group.all p) && es.all p) := by
  induction es generalizing gs with
  | nil=>simp
  | cons ev es ih=>
    rw [List.foldl_cons,ih,all_group_entry,List.all_cons]
    exact Bool.and_assoc ..

theorem all_eventGroups (p : Event→Bool) (es : List Event) :
    (eventGroups es).all (fun group=>group.all p)=es.all p := by
  change ((es.foldl pushGroupEntry []).reverse.map List.reverse).all (fun group=>group.all p)=_
  rw [List.all_map]
  simp only [Function.comp_def,List.all_reverse]
  simpa using all_group_fold p [] es

theorem group_members {es group : List Event} (hg : group∈eventGroups es) {ev : Event}
    (he : ev∈group) : ev∈es := by
  let p : Event→Bool := fun e=>decide (e∈es)
  have hp : es.all p=true := by apply List.all_eq_true.mpr; intro e he; simp [p,he]
  rw [←all_eventGroups p es] at hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hp group hg) ev he)

theorem empty_sweep_exact (g : Geometry) (s : State) (a b : Nat) (es : List Event)
    (hn : ∀ ev∈es, noOtherHeart s a ev) :
    sweepApply g s a b es =
    if es.all (safeEvent s a) && s.cells[b]!.id==0 then some (s,[]) else none := by
  rw [sweepApply_planned]
  unfold sweepPlanned
  change (match (sweepLoop g a (eventGroups es) (sweepZero s [])).fst with
    | some out=>out
    | none=>if (sweepLoop g a (eventGroups es) (sweepZero s [])).snd.snd.snd.cells[b]!.id != 0 then none
      else some ((sweepLoop g a (eventGroups es) (sweepZero s [])).snd.snd.snd,
        (sweepLoop g a (eventGroups es) (sweepZero s [])).snd.snd.fst))=_
  obtain ⟨tail,ht⟩ := sweepLoop_empty g s a [] (eventGroups es) rfl
    (fun group hg ev he=>hn ev (group_members hg he))
  rw [all_eventGroups] at ht
  rw [ht]
  cases hs : es.all (safeEvent s a) <;> simp [hs,sweepZero,sweepFail] <;>
    by_cases hb : s.cells[b]!.id=0 <;> simp [hb]

end HyperbolicBugma.EmptySweepExact
