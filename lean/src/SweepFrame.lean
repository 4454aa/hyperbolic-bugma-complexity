import WriteFrame

namespace HyperbolicBugma.SweepFrame
open HyperbolicBugma.Game
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.WriteFrame

def mapEvent (f off : Nat → Nat) (ev : Event) : Event :=
  ⟨ev.cell.map f,
    match ev.cell with
    | none => ev.port
    | some q => ev.port.map (heading off q),
    ev.rank,ev.rankEnd⟩

def relabelGroup (f off : Nat → Nat) (gs : List (List Event)) : List (List Event) :=
  gs.map (List.map (mapEvent f off))

def pushGroupEntry (gs : List (List Event)) (ev : Event) : List (List Event) :=
  match gs with
  | [] => [[ev]]
  | []::rest => [ev]::rest
  | (a::as)::rest => if a.rank==ev.rank then (ev::a::as)::rest else [ev]::gs

theorem groupEntry_commutes (f off : Nat → Nat) (gs : List (List Event)) (ev : Event) :
    pushGroupEntry (relabelGroup f off gs) (mapEvent f off ev) =
      relabelGroup f off (pushGroupEntry gs ev) := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    cases g with
    | nil => rfl
    | cons a as =>
      simp [relabelGroup,pushGroupEntry,mapEvent]
      split <;> rfl

theorem foldGroup_commutes (f off : Nat → Nat) (es : List Event) (gs : List (List Event)) :
    (es.map (mapEvent f off)).foldl pushGroupEntry (relabelGroup f off gs) =
      relabelGroup f off (es.foldl pushGroupEntry gs) := by
  induction es generalizing gs with
  | nil => rfl
  | cons ev es ih =>
    simp only [List.map_cons,List.foldl_cons,groupEntry_commutes]
    exact ih _

/-- Relabeling does not change the temporal grouping or ordering of sweep
    contacts. The entire rank and rank-end information is preserved. -/
theorem eventGroups_commutes (f off : Nat → Nat) (es : List Event) :
    eventGroups (es.map (mapEvent f off)) = relabelGroup f off (eventGroups es) := by
  change ((es.map (mapEvent f off)).foldl pushGroupEntry []).reverse.map List.reverse =
    relabelGroup f off ((es.foldl pushGroupEntry []).reverse.map List.reverse)
  rw [show ([] : List (List Event)) = relabelGroup f off [] by rfl,foldGroup_commutes]
  simp [relabelGroup,List.map_reverse,List.map_map,Function.comp_def]

theorem filter_active (f off : Nat → Nat) (es : List Event) (rank : Nat) :
    (es.map (mapEvent f off)).filter (fun ev => ev.rankEnd≥rank) =
      (es.filter (fun ev => ev.rankEnd≥rank)).map (mapEvent f off) := by
  induction es with
  | nil => rfl
  | cons ev es ih =>
    by_cases h : ev.rankEnd≥rank <;>
      simp [mapEvent,h,ih]

theorem contains_map {f : Nat → Nat} (h : ∀ a b, f a=f b → a=b)
    (xs : List Nat) (q : Nat) : (xs.map f).contains (f q)=xs.contains q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have hh := h a q he
    simpa [hh] using ha
  · intro hq
    exact ⟨q,hq,rfl⟩

/-- Two independently planned pushes conflict exactly when the relabelled
    plans conflict. This is a check on the write sets, not on animation or
    timing. -/
theorem conflict_commutes {f : Nat → Nat} (hf : ∀ a b, f a=f b → a=b)
    (cells touched : List Nat) :
    (cells.map f).any (fun q => (touched.map f).contains q) =
      cells.any (fun q => touched.contains q) := by
  induction cells with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons,List.any_cons,contains_map hf,ih]

theorem plan_cells_commutes (f off : Nat → Nat) (ms : List (Nat×Nat×Nat)) :
    (relabel f off ms).flatMap (fun (a,b,_) => [a,b]) =
      (ms.flatMap (fun (a,b,_) => [a,b])).map f := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    rcases a with ⟨q,r,h⟩
    simp only [relabel,List.map_cons,List.flatMap_cons,List.map_append,List.map_nil] at ih ⊢
    rw [ih]

theorem plan_sources_commute (f off : Nat → Nat) (ms : List (Nat×Nat×Nat)) :
    (relabel f off ms).map Prod.fst=(ms.map Prod.fst).map f := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    rcases a with ⟨q,r,h⟩
    simp [relabel,ih]



abbrev Plan := MProd (List Nat) (MProd (List (Nat×Nat×Nat)) (List Nat))
abbrev Acc := MProd (Option (Option (State×List Nat))) Plan

/-- The planner accumulator is separated from the application of all
    accepted disjoint pushes. This is the very same loop as groupPush. -/
def planEntry (g : Geometry) (s : State) (protectedCell : Nat)
    (ev : Event) (acc : Acc) : ForInStep Acc := Id.run do
  let moved := acc.2.1
  let planned := acc.2.2.1
  let touched := acc.2.2.2
  if ev.cell==some protectedCell then return .yield ⟨none,moved,planned,touched⟩
  let some q := ev.cell | return .done ⟨some none,moved,planned,touched⟩
  let id := s.cells[q]!.id
  if id==0 then return .yield ⟨none,moved,planned,touched⟩
  if !(heart id) then return .done ⟨some none,moved,planned,touched⟩
  let some port := ev.port | return .done ⟨some none,moved,planned,touched⟩
  let some moves := pushPlan g s q port (some protectedCell) |
    return .done ⟨some none,moved,planned,touched⟩
  let cells := moves.flatMap (fun (a,b,_) => [a,b])
  if cells.any (fun q => touched.contains q) then
    return .done ⟨some none,moved,planned,touched⟩
  return .yield ⟨none,moved++moves.map Prod.fst,planned++moves.reverse,touched++cells⟩

def planLoop (g : Geometry) (s : State) (p : Nat) : List Event → Acc → Acc
  | [],a => a
  | ev::es,a =>
    match planEntry g s p ev a with
    | .done b => b
    | .yield b => planLoop g s p es b

theorem planLoop_eq (g : Geometry) (s : State) (p : Nat) (es : List Event) (a : Acc) :
    (forIn (m:=Id) es a (planEntry g s p)) = planLoop g s p es a := by
  induction es generalizing a with
  | nil => rfl
  | cons ev es ih =>
    rw [List.forIn_cons,planLoop]
    cases h : planEntry g s p ev a with
    | done b => rfl
    | yield b => exact ih b

theorem commitLoop_eq (ms : List (Nat×Nat×Nat)) (s : State) :
    (forIn (m:=Id) ms s (fun m s => .yield (applyMove s m))) = ms.foldl applyMove s := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [List.forIn_cons,List.foldl_cons]
    exact ih _

def groupPlanned (g : Geometry) (s : State) (es : List Event) (p : Nat) : Option (State×List Nat) :=
  let a := planLoop g s p es ⟨none,[],[],[]⟩
  match a.1 with
  | some out => out
  | none => some (a.2.2.1.foldl applyMove s,a.2.1)



def mapAcc (f off : Nat→Nat) (a : Acc) : Acc :=
  ⟨a.1,a.2.1.map f,relabel f off a.2.2.1,a.2.2.2.map f⟩
def mapStep (f off : Nat→Nat) : ForInStep Acc → ForInStep Acc
  | .done a => .done (mapAcc f off a)
  | .yield a => .yield (mapAcc f off a)

def localPlanAgreement (g g' : Geometry) (s t : State) (f off : Nat→Nat) (p : Nat) (ev : Event) : Prop :=
  (∀ q, ev.cell=some q → t.cells[f q]!.id=s.cells[q]!.id) ∧
  (∀ q h, ev.cell=some q → ev.port=some h →
    pushPlan g' t (f q) (heading off q h) (some (f p)) =
      (pushPlan g s q h (some p)).map (relabel f off))

theorem entry_commutes {g g' : Geometry} {s t : State} {f off : Nat→Nat} {p : Nat} {ev : Event}
    (hf : ∀ a b, f a=f b → a=b) (he : localPlanAgreement g g' s t f off p ev) (a : Acc) :
    planEntry g' t (f p) (mapEvent f off ev) (mapAcc f off a) =
      mapStep f off (planEntry g s p ev a) := by
  cases hc : ev.cell with
  | none =>
    simp [Id.run,planEntry,mapEvent,hc,mapAcc,mapStep]
  | some q =>
    have hid := he.1 q hc
    by_cases hq : q=p
    · subst q
      simp [Id.run,planEntry,mapEvent,hc,mapAcc,mapStep]
    · have hq' : f q≠f p := fun h => hq (hf q p h)
      by_cases hi : s.cells[q]!.id=0
      · simp [Id.run,planEntry,mapEvent,hc,mapAcc,mapStep,hq,hq',hid,hi]
      · by_cases hh : heart s.cells[q]!.id=true
        · cases hp : ev.port with
          | none =>
            simp [Id.run,planEntry,mapEvent,hc,hp,mapAcc,mapStep,hq,hq',hid,hi,hh]
          | some port =>
            have hp' := he.2 q port hc hp
            cases hm : pushPlan g s q port (some p) with
            | none => simp [Id.run,planEntry,mapEvent,hc,hp,mapAcc,mapStep,hq,hq',hid,hi,hh,hp',hm,Option.map]
            | some ms =>
              simp [Id.run,planEntry,mapEvent,hc,hp,mapAcc,hq,hq',hid,hi,hh,hp',hm,Option.map]
              rw [plan_cells_commutes,conflict_commutes hf]
              split
              · rfl
              · simp [mapStep,mapAcc,relabel,List.map_append,List.map_reverse,plan_sources_commute]
        · simp [Id.run,planEntry,mapEvent,hc,mapAcc,mapStep,hq,hq',hid,hi,hh]

theorem planLoop_commutes {g g' : Geometry} {s t : State} {f off : Nat→Nat} {p : Nat}
    (hf : ∀ a b, f a=f b → a=b) {es : List Event}
    (he : ∀ ev∈es, localPlanAgreement g g' s t f off p ev)
    (a : Acc) :
    planLoop g' t (f p) (es.map (mapEvent f off)) (mapAcc f off a) =
      mapAcc f off (planLoop g s p es a) := by
  induction es generalizing a with
  | nil => rfl
  | cons ev es ih =>
    simp only [List.map_cons,planLoop,entry_commutes hf (he ev (by simp))]
    cases hs : planEntry g s p ev a with
    | done b => rfl
    | yield b => exact ih (fun e h => he e (by simp [h])) b

end HyperbolicBugma.SweepFrame
