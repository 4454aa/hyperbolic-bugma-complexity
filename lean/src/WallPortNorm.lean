import SweepActual
import TransitionBridge
namespace HyperbolicBugma.WallPortNorm
open HyperbolicBugma.Game HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame

def norm (e : Event) : Event := if e.cell.isNone then {e with port:=none} else e
def normGroups (gs : List (List Event)) := gs.map (List.map norm)
theorem norm_rank (e : Event) : (norm e).rank=e.rank := by unfold norm; split <;> rfl
theorem norm_end (e : Event) : (norm e).rankEnd=e.rankEnd := by unfold norm; split <;> rfl
theorem norm_cell (e : Event) : (norm e).cell=e.cell := by unfold norm; split <;> rfl
theorem groupEntry_norm (gs : List (List Event)) (e : Event) :
    pushGroupEntry (normGroups gs) (norm e)=normGroups (pushGroupEntry gs e) := by
  cases gs with
  | nil=>rfl
  | cons g gs=>
    cases g with
    | nil=>rfl
    | cons a as=>simp [normGroups,pushGroupEntry,norm_rank]; split <;> rfl

theorem foldGroup_norm (es : List Event) (gs : List (List Event)) :
    (es.map norm).foldl pushGroupEntry (normGroups gs)=normGroups (es.foldl pushGroupEntry gs) := by
  induction es generalizing gs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,List.foldl_cons,groupEntry_norm]; exact ih _

theorem eventGroups_norm (es : List Event) : eventGroups (es.map norm)=normGroups (eventGroups es) := by
  change ((es.map norm).foldl pushGroupEntry []).reverse.map List.reverse =
    normGroups ((es.foldl pushGroupEntry []).reverse.map List.reverse)
  rw [show ([] : List (List Event))=normGroups [] by rfl,foldGroup_norm]
  simp [normGroups,List.map_reverse,List.map_map,Function.comp_def]

theorem planEntry_norm (g : Geometry) (s : State) (p : Nat) (e : Event) (a : Acc) :
    planEntry g s p (norm e) a=planEntry g s p e a := by
  cases he : e.cell with
  | none=>simp [norm,he,planEntry]
  | some q=>simp [norm,he]

theorem planLoop_norm (g : Geometry) (s : State) (p : Nat) (es : List Event) (a : Acc) :
    planLoop g s p (es.map norm) a=planLoop g s p es a := by
  induction es generalizing a with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,planLoop,planEntry_norm]
    cases he : planEntry g s p x a with
    | done z=>rfl
    | yield z=>exact ih z

theorem groupPush_norm (g : Geometry) (s : State) (p : Nat) (es : List Event) :
    groupPush g s (es.map norm) p=groupPush g s es p := by
  rw [groupPush_planned,groupPush_planned]
  unfold groupPlanned
  rw [planLoop_norm]

theorem filter_norm (es : List Event) (k : Nat) :
    (es.map norm).filter (fun e=>e.rankEnd≥k)=(es.filter (fun e=>e.rankEnd≥k)).map norm := by
  induction es with
  | nil=>rfl
  | cons x xs ih=>by_cases h : x.rankEnd≥k <;> simp [norm_end,h,ih]

theorem occupied_norm (s : State) (a : Nat) (e : Event) : occupied s a (norm e)=occupied s a e := by
  unfold occupied
  rw [norm_cell]

theorem any_occupied_norm (s : State) (a : Nat) (es : List Event) :
    (es.map norm).any (occupied s a)=es.any (occupied s a) := by
  induction es with
  | nil=>rfl
  | cons x xs ih=>simp [occupied_norm,ih]

def normAcc (r : SweepAcc) : SweepAcc := ⟨r.1,r.2.1.map norm,r.2.2.1,r.2.2.2⟩
def normStep : ForInStep SweepAcc→ForInStep SweepAcc
  | .done r=>.done (normAcc r)
  | .yield r=>.yield (normAcc r)

theorem sweepEntry_norm (g : Geometry) (a : Nat) (es : List Event) (r : SweepAcc) :
    sweepEntry g a (es.map norm) (normAcc r)=normStep (sweepEntry g a es r) := by
  cases es with
  | nil=>rfl
  | cons e es=>
    unfold sweepEntry
    simp only [List.map_cons,normAcc,MProd.fst,MProd.snd,List.head?_cons,Id.run,bind,Pure.pure]
    rw [←List.map_cons,groupPush_norm]
    cases hx : groupPush g r.2.2.2 (e::es) a with
    | none=>rfl
    | some v=>
      rcases v with ⟨s,ms⟩
      simp only [norm_rank,filter_norm,←List.map_append,any_occupied_norm]
      split <;> rfl

theorem sweepLoop_norm (g : Geometry) (a : Nat) (gs : List (List Event)) (r : SweepAcc) :
    sweepLoop g a (normGroups gs) (normAcc r)=normAcc (sweepLoop g a gs r) := by
  induction gs generalizing r with
  | nil=>rfl
  | cons e es ih=>
    simp only [normGroups,List.map_cons,sweepLoop,sweepEntry_norm]
    cases he : sweepEntry g a e r with
    | done v=>rfl
    | yield v=>exact ih v

theorem sweepApply_norm (g : Geometry) (s : State) (a b : Nat) (es : List Event) :
    sweepApply g s a b (es.map norm)=sweepApply g s a b es := by
  rw [sweepApply_planned,sweepApply_planned]
  unfold sweepPlanned
  rw [eventGroups_norm]
  rw [show (⟨none,[],[],s⟩ : SweepAcc)=normAcc ⟨none,[],[],s⟩ by rfl,sweepLoop_norm]
  rfl


theorem norm_mapEvent (f off : Nat→Nat) (e : Event) :
    norm (mapEvent f off e)=mapEvent f off (norm e) := by
  cases h : e.cell <;> simp [norm,mapEvent,h]

theorem map_norm (f off : Nat→Nat) (es : List Event) :
    (es.map norm).map (mapEvent f off)=(es.map (mapEvent f off)).map norm := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro e he
  exact (norm_mapEvent f off e).symm

theorem carryComplete_norm (g : Geometry) (stack : List (Nat×Nat×Nat))
    (k : Nat) (r : CarryAcc) (a b bh id : Nat) (es : List Event) :
    carryComplete g stack k r a b bh id (es.map norm)=carryComplete g stack k r a b bh id es := by
  unfold carryComplete
  rw [sweepApply_norm]

end HyperbolicBugma.WallPortNorm
