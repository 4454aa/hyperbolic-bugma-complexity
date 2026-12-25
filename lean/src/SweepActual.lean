import GroupActual
namespace HyperbolicBugma.SweepFrame
open HyperbolicBugma.Game
open HyperbolicBugma.WriteFrame
open HyperbolicBugma.DamageFrame (related)

abbrev SweepAcc := MProd (Option (Option (State×List Nat))) (MProd (List Event) (MProd (List Nat) State))

def occupied (s : State) (a : Nat) (ev : Event) : Bool :=
  match ev.cell with
  | none => false
  | some q => q != a && s.cells[q]!.id != 0

def sweepEntry (g : Geometry) (a : Nat) (group : List Event) (r : SweepAcc) : ForInStep SweepAcc := Id.run do
  let active := r.snd.fst
  let moved := r.snd.snd.fst
  let t := r.snd.snd.snd
  let some first := group.head? | return .yield ⟨none,active,moved,t⟩
  let some (s',pushed) := groupPush g t group a | return .done ⟨some none,active,moved,t⟩
  let moved := moved ++ pushed
  let active := active.filter (fun ev=>ev.rankEnd≥first.rank) ++ group
  if active.any (occupied s' a) then return .done ⟨some none,active,moved,s'⟩
  return .yield ⟨none,active,moved,s'⟩

def sweepLoop (g : Geometry) (a : Nat) : List (List Event) → SweepAcc → SweepAcc
  | [],r => r
  | group::groups,r =>
    match sweepEntry g a group r with
    | .done r' => r'
    | .yield r' => sweepLoop g a groups r'

theorem sweepLoop_eq (g : Geometry) (a : Nat) (es : List (List Event)) (r : SweepAcc) :
    forIn (m:=Id) es r (sweepEntry g a) = sweepLoop g a es r := by
  induction es generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,sweepLoop]
    cases h : sweepEntry g a x r with
    | done b => rfl
    | yield b => exact ih b

def sweepPlanned (g : Geometry) (s : State) (a b : Nat) (events : List Event) : Option (State×List Nat) :=
  let r := sweepLoop g a (eventGroups events) ⟨none,[],[],s⟩
  match r.1 with
  | some out => out
  | none => if r.snd.snd.snd.cells[b]!.id != 0 then none else some (r.snd.snd.snd,r.snd.snd.fst)

theorem sweepApply_planned (g : Geometry) (s : State) (a b : Nat) (es : List Event) :
    sweepApply g s a b es=sweepPlanned g s a b es := by
  unfold sweepApply sweepPlanned
  rw [← sweepLoop_eq]
  simp only [Id.run,bind,Pure.pure]
  let r := forIn (m:=Id) (eventGroups es) (⟨none,[],[],s⟩ : SweepAcc) (sweepEntry g a)
  change (match r.fst with
    | none => if r.snd.snd.snd.cells[b]!.id != 0 then none else some (r.snd.snd.snd,r.snd.snd.fst)
    | some out => out) = _
  cases r.fst <;> rfl


def eventsIn (R : Nat→Prop) (es : List Event) : Prop :=
  ∀ ev∈es, ∀ q, ev.cell=some q → R q

theorem eventsIn_append {R : Nat→Prop} {xs ys : List Event}
    (hx : eventsIn R xs) (hy : eventsIn R ys) : eventsIn R (xs++ys) := by
  intro e he q hq
  rcases List.mem_append.mp he with h|h
  · exact hx e h q hq
  · exact hy e h q hq

theorem eventsIn_filter {R : Nat→Prop} {es : List Event} {p : Event→Bool}
    (h : eventsIn R es) : eventsIn R (es.filter p) := by
  intro e he q hq
  exact h e (List.mem_filter.mp he).1 q hq

theorem occupied_commutes {R : Nat→Prop} {f off : Nat→Nat} {s t : State} {a : Nat}
    (h : agreeBoard R f off s t) (hf : ∀ x y, f x=f y → x=y)
    {ev : Event} (he : ∀ q,ev.cell=some q→R q) :
    occupied t (f a) (mapEvent f off ev)=occupied s a ev := by
  cases hc : ev.cell with
  | none => simp [occupied,mapEvent,hc]
  | some q =>
    have hid : t.cells[f q]!.id=s.cells[q]!.id := by simp [(h q (he q hc)).2.2,mapEntity]
    by_cases hqa : q=a
    · simp [occupied,mapEvent,hc,hqa]
    · have hfqa : f q≠f a := fun h => hqa (hf q a h)
      have hb : (q != a)=true := bne_iff_ne.mpr hqa
      have hb' : (f q != f a)=true := bne_iff_ne.mpr hfqa
      simp [occupied,mapEvent,hc,hid,hb,hb']

theorem any_occupied_commutes {R : Nat→Prop} {f off : Nat→Nat} {s t : State} {a : Nat}
    (h : agreeBoard R f off s t) (hf : ∀ x y, f x=f y → x=y)
    {es : List Event} (he : eventsIn R es) :
    (es.map (mapEvent f off)).any (occupied t (f a)) = es.any (occupied s a) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.any_cons]
    rw [occupied_commutes h hf (he e (by simp)),ih (fun ev hev=>he ev (by simp [hev]))]

/-- We express the loop invariant relationally. The option tag is either
failure or active, never an embedded successful state. -/
def sweepAccRel (R : Nat→Prop) (f off : Nat→Nat) (r u : SweepAcc) : Prop :=
  (r.1=none ∨ r.1=some none) ∧ u.1=r.1 ∧
    u.snd.fst=r.snd.fst.map (mapEvent f off) ∧ u.snd.snd.fst=r.snd.snd.fst.map f ∧
    related R f off r.snd.snd.snd u.snd.snd.snd ∧ eventsIn R r.snd.fst

def sweepStepRel (R : Nat→Prop) (f off : Nat→Nat) :
    ForInStep SweepAcc → ForInStep SweepAcc → Prop
  | .done r,.done u => sweepAccRel R f off r u
  | .yield r,.yield u => sweepAccRel R f off r u
  | _,_ => False

theorem sweepEntry_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry} {a : Nat}
    {r u : SweepAcc} {group : List Event}
    (hf : ∀ x y, f x=f y → x=y) (hm : sweepAccRel R f off r u)
    (he : eventsIn R group)
    (hgroup : groupRelated R f off (groupPush g r.snd.snd.snd group a)
      (groupPush g' u.snd.snd.snd (group.map (mapEvent f off)) (f a))) :
    sweepStepRel R f off (sweepEntry g a group r)
      (sweepEntry g' (f a) (group.map (mapEvent f off)) u) := by
  rcases hm with ⟨_,htag,hactive,hmoved,hrel,hreg⟩
  cases group with
  | nil =>
    simp [sweepEntry,Id.run,sweepStepRel,sweepAccRel,hactive,hmoved,hrel,hreg]
  | cons ev es =>
    have hp : eventsIn R (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es) :=
      eventsIn_append (eventsIn_filter hreg) he
    cases hg : groupPush g r.snd.snd.snd (ev::es) a with
    | none =>
      cases hg' : groupPush g' u.snd.snd.snd (mapEvent f off ev :: es.map (mapEvent f off)) (f a) with
      | none =>
        simp [sweepEntry,Id.run,sweepStepRel,sweepAccRel,hg,hg',hactive,hmoved,hrel,hreg]
      | some v => simp [groupRelated,hg,hg'] at hgroup
    | some v =>
      cases hg' : groupPush g' u.snd.snd.snd (mapEvent f off ev :: es.map (mapEvent f off)) (f a) with
      | none => simp [groupRelated,hg,hg'] at hgroup
      | some v' =>
        rcases v with ⟨s,ms⟩
        rcases v' with ⟨t,ns⟩
        simp only [List.map_cons,hg,hg'] at hgroup
        obtain ⟨hnew,hmov⟩ := hgroup
        have hact : (u.snd.fst.filter (fun e=>e.rankEnd≥(mapEvent f off ev).rank) ++ (ev::es).map (mapEvent f off)) =
            (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es).map (mapEvent f off) := by
          rw [hactive]
          change ((r.snd.fst.map (mapEvent f off)).filter (fun e=>e.rankEnd≥ev.rank) ++ (ev::es).map (mapEvent f off)) = _
          rw [filter_active,List.map_append]
        have hAny := any_occupied_commutes hnew.1 hf (a:=a) hp
        simp only [sweepEntry,Id.run,List.head?_cons,List.map_cons,hg,hg',bind,Pure.pure]
        -- The abstract active set and the actual one have identical occupancy.
        have hgmap : groupPush g' u.snd.snd.snd (mapEvent f off ev :: es.map (mapEvent f off)) (f a)=some (t,ns) := hg'
        have hact' : (u.snd.fst.filter (fun e=>e.rankEnd≥(mapEvent f off ev).rank) ++ mapEvent f off ev :: es.map (mapEvent f off)) =
            (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es).map (mapEvent f off) := hact
        rw [hact',hAny]
        have hmm : u.snd.snd.fst ++ ns=(r.snd.snd.fst ++ ms).map f := by
          rw [hmoved,hmov,List.map_append]
        split
        · exact ⟨Or.inr rfl,rfl,rfl,hmm,hnew,hp⟩
        · exact ⟨Or.inl rfl,rfl,rfl,hmm,hnew,hp⟩


def groupAgreement (R : Nat→Prop) (g g' : Geometry) (f off : Nat→Nat) (a : Nat) (es : List Event) : Prop :=
  ∀ s t, related R f off s t →
    (∀ e∈es,localPlanAgreement g g' s t f off a e) ∧
    (∀ e∈es,plansIn R g s a e)

theorem sweepLoop_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry} {a : Nat}
    (hf : ∀ x y, f x=f y → x=y) {gs : List (List Event)}
    (he : ∀ group∈gs,eventsIn R group)
    (hg : ∀ group∈gs,groupAgreement R g g' f off a group)
    {r u : SweepAcc} (hm : sweepAccRel R f off r u) :
    sweepAccRel R f off (sweepLoop g a gs r)
      (sweepLoop g' (f a) (relabelGroup f off gs) u) := by
  induction gs generalizing r u with
  | nil => exact hm
  | cons group gs ih =>
    have hp := hg group (by simp) r.snd.snd.snd u.snd.snd.snd hm.2.2.2.2.1
    have hgroup := group_commutes hm.2.2.2.2.1 hf hp.1 hp.2
    have hstep := sweepEntry_commutes hf hm (he group (by simp)) hgroup
    simp only [relabelGroup,List.map_cons,sweepLoop]
    cases hs : sweepEntry g a group r with
    | done r' =>
      cases hu : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
      | done u' => exact (by simpa [hs,hu,sweepStepRel] using hstep)
      | yield u' => simp [hs,hu,sweepStepRel] at hstep
    | yield r' =>
      cases hu : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
      | done u' => simp [hs,hu,sweepStepRel] at hstep
      | yield u' =>
        exact ih (fun gr h=>he gr (by simp [h])) (fun gr h=>hg gr (by simp [h]))
          (by simpa [hs,hu,sweepStepRel] using hstep)

theorem sweep_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry} {a b : Nat}
    {s t : State} {es : List Event}
    (hf : ∀ x y, f x=f y→x=y) (hm : related R f off s t) (hb : R b)
    (he : ∀ group∈eventGroups es,eventsIn R group)
    (hg : ∀ group∈eventGroups es,groupAgreement R g g' f off a group) :
    groupRelated R f off (sweepApply g s a b es)
      (sweepApply g' t (f a) (f b) (es.map (mapEvent f off))) := by
  rw [sweepApply_planned,sweepApply_planned]
  unfold sweepPlanned
  rw [eventGroups_commutes]
  let r : SweepAcc := ⟨none,[],[],s⟩
  let u : SweepAcc := ⟨none,[],[],t⟩
  have hinit : sweepAccRel R f off r u := ⟨Or.inl rfl,rfl,rfl,rfl,hm,by simp [r,eventsIn]⟩
  have hloop := sweepLoop_commutes hf he hg hinit
  generalize hr : sweepLoop g a (eventGroups es) r = r' at hloop
  generalize hu : sweepLoop g' (f a) (relabelGroup f off (eventGroups es)) u = u' at hloop
  dsimp only
  rcases hloop with ⟨htag,htag',_,hmov,hrel,_⟩
  rcases htag with h|h
  · have hid : u'.snd.snd.snd.cells[f b]!.id=r'.snd.snd.snd.cells[b]!.id := by
      simp [(hrel.1 b hb).2.2,mapEntity]
    simp only [htag',h,hid]
    split
    · trivial
    · exact ⟨hrel,hmov⟩
  · simp [htag',h,groupRelated]

end HyperbolicBugma.SweepFrame


