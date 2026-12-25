import SweepActual
import FinishFrame
import Init.Data.Range.Lemmas
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.SweepFrame
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.ScanFrame (relabelHearts)

abbrev CarryAcc := MProd (List Nat) State

def carryComplete (g : Geometry) (stack : List (Nat×Nat×Nat))
    (k : Nat) (r : CarryAcc) (a b bh id : Nat) (events : List Event) :
    Except String (ForInStep CarryAcc) :=
  match sweepApply g r.snd a b events with
  | none => .ok (.done ⟨r.fst,r.snd⟩)
  | some (trial,pushed) =>
    let s := clear (write trial b id bh) a
    if k+1<stack.length ∧ (scan g s s.player).length<k+1 then
      .ok (.done ⟨r.fst++pushed,s⟩)
    else .ok (.yield ⟨r.fst++pushed,s⟩)

def carryEntry (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat))
    (targets : List (Nat×Nat)) (k : Nat) (r : CarryAcc) :
    Except String (ForInStep CarryAcc) :=
  let a := (stack[k]?.getD default).fst
  let ah := (stack[k]?.getD default).snd.fst
  let id := (stack[k]?.getD default).snd.snd
  match targets[k]? with
  | none => .ok (.done ⟨r.fst,r.snd⟩)
  | some (b,bh) =>
    if (a∈r.fst ∨ r.snd.cells[a]!.id≠id) ∨ r.snd.cells[a]!.h≠ah then
      .ok (.done ⟨r.fst,r.snd⟩)
    else if d=2 then
      match step g a ((ah+2)%4) with
      | none => .error "axial target missing"
      | some (_,hd) => carryComplete g stack k r a b bh id [⟨some a,none,0,0⟩,⟨some b,some hd,1,1⟩]
    else match g.sweep p port h (k+1) with
      | none => .error "sweep table missing"
      | some es => carryComplete g stack k r a b bh id es

theorem carryEntry_def (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) :
    (fun (k : Nat) (r : CarryAcc) =>
      match targets[k]? with
      | some (b,bh) =>
        if ((stack[k]?.getD default).fst∈r.fst ∨
            ¬r.snd.cells[(stack[k]?.getD default).fst]!.id=(stack[k]?.getD default).snd.snd) ∨
            ¬r.snd.cells[(stack[k]?.getD default).fst]!.h=(stack[k]?.getD default).snd.fst then
          Except.ok (ForInStep.done ⟨r.fst,r.snd⟩)
        else if d=2 then
          match step g (stack[k]?.getD default).fst (((stack[k]?.getD default).snd.fst+2)%4) with
          | some (_,hd) =>
            match sweepApply g r.snd (stack[k]?.getD default).fst b
              [⟨some (stack[k]?.getD default).fst,none,0,0⟩,⟨some b,some hd,1,1⟩] with
            | some (trial,pushed) =>
              let s := clear (write trial b (stack[k]?.getD default).snd.snd bh) (stack[k]?.getD default).fst
              if k+1<stack.length ∧ (scan g s s.player).length<k+1 then
                Except.ok (ForInStep.done ⟨r.fst++pushed,s⟩)
              else Except.ok (ForInStep.yield ⟨r.fst++pushed,s⟩)
            | _ => Except.ok (ForInStep.done ⟨r.fst,r.snd⟩)
          | _ => Except.error "axial target missing"
        else
          match g.sweep p port h (k+1) with
          | some es =>
            match sweepApply g r.snd (stack[k]?.getD default).fst b es with
            | some (trial,pushed) =>
              let s := clear (write trial b (stack[k]?.getD default).snd.snd bh) (stack[k]?.getD default).fst
              if k+1<stack.length ∧ (scan g s s.player).length<k+1 then
                Except.ok (ForInStep.done ⟨r.fst++pushed,s⟩)
              else Except.ok (ForInStep.yield ⟨r.fst++pushed,s⟩)
            | _ => Except.ok (ForInStep.done ⟨r.fst,r.snd⟩)
          | _ => Except.error "sweep table missing"
      | _ => Except.ok (ForInStep.done ⟨r.fst,r.snd⟩)) =
        carryEntry g p port h d stack targets := by
  funext k r
  unfold carryEntry
  cases hh : targets[k]? with
  | none => rfl
  | some z =>
    rcases z with ⟨b,bh⟩
    simp only [hh]
    split
    · rfl
    · by_cases hd : d=2
      · simp only [hd,if_true]
        cases he : step g (stack[k]?.getD default).fst (((stack[k]?.getD default).snd.fst+2)%4) with
        | none => rfl
        | some z =>
          rcases z with ⟨q,port⟩
          simp only [carryComplete]
          cases hs : sweepApply g r.snd (stack[k]?.getD default).fst b [⟨some (stack[k]?.getD default).fst,none,0,0⟩,⟨some b,some port,1,1⟩] with
          | none => rfl
          | some z => cases z; rfl
      · simp only [hd,if_false]
        cases he : g.sweep p port h (k+1) with
        | none => rfl
        | some es =>
          simp only [carryComplete]
          cases hs : sweepApply g r.snd (stack[k]?.getD default).fst b es with
          | none => rfl
          | some z => cases z; rfl


def carryLoop (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat))
    (targets : List (Nat×Nat)) : List Nat→CarryAcc→Except String CarryAcc
  | [],r=>.ok r
  | k::ks,r=>do
    match ← carryEntry g p port h d stack targets k r with
    | .done r' => return r'
    | .yield r' => carryLoop g p port h d stack targets ks r'

theorem carryLoop_eq (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat))
    (targets : List (Nat×Nat)) (ks : List Nat) (r : CarryAcc) :
    forIn ks r (carryEntry g p port h d stack targets)=carryLoop g p port h d stack targets ks r := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    rw [List.forIn_cons,carryLoop]
    cases he : carryEntry g p port h d stack targets k r with
    | error e => rfl
    | ok x => cases x with
      | done r' => rfl
      | yield r' => exact ih r'

def transitionSplit (g : Geometry) (old : State) (d : Nat) : Except String (Option State) := do
  if old.status != 0 || d≥4 then return none
  let p := old.player
  let h := old.cells[p]!.h
  let port := (h+d)%4
  let some (q,transported) := step g p port | return none
  let stack := scan g old p
  let s ← if heart old.cells[q]!.id then
      let some moves := pushPlan g old q transported | pure none
      pure (some (commitPush old moves))
    else pure (some old)
  let some s := s | return none
  if enemy s.cells[q]!.id then
    let id := s.cells[q]!.id
    let s := damage g s q
    let s := if id==11 then damage g s p else s
    return some (finish g s)
  else if s.cells[q]!.id==0 then
    let nh := (transported+4-d)%4
    let s := {write (clear s p) q 1 nh with player := q}
    if d==0 then return some (finish g s)
    else
      let targets := ray g q nh
      let r ← carryLoop g p port h d stack targets (List.range' 0 stack.length) ⟨[],s⟩
      return some (finish g r.2)
  else return none

theorem finish_forIn_congr (g : Geometry) (xs : List Nat) (r : CarryAcc)
    {f f' : Nat→CarryAcc→Except String (ForInStep CarryAcc)}
    (h : ∀ k a, f k a=f' k a) :
    (fun a=>some (finish g a.snd)) <$> (forIn xs r f) =
      (fun a=>some (finish g a.snd)) <$> (forIn xs r f') := by
  rw [show f=f' from funext (fun k=> funext (h k))]

theorem transition_eq (g : Geometry) (old : State) (d : Nat) :
    transition g old d = transitionSplit g old d := by
  unfold transition transitionSplit
  simp only [Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← carryLoop_eq]
  by_cases hs : (old.status != 0 || decide (d≥4))=true
  · simp [hs]
  · simp only [hs,if_false]
    cases hg : step g old.player ((old.cells[old.player]!.h+d)%4) with
    | none => rfl
    | some z =>
      rcases z with ⟨q,td⟩
      by_cases hp : heart old.cells[q]!.id=true
      · simp [hg,hp]
        cases hm : pushPlan g old q td with
        | none => rfl
        | some moves =>
          simp [hm,bind,Except.bind,Pure.pure,Except.pure]
          by_cases he : enemy (commitPush old moves).cells[q]!.id=true
          · simp [he]; split <;> rfl
          · simp [he]
            by_cases hz : (commitPush old moves).cells[q]!.id=0
            · simp [hz]
              by_cases hd : d=0
              · simp [hd]
              · simp [hd]
                apply finish_forIn_congr
                intro k r
                unfold carryEntry
                cases ht : (ray g q ((td+4-d)%4))[k]? with
                | none => rfl
                | some z =>
                  rcases z with ⟨b,bh⟩
                  simp only [ht]
                  split
                  · rfl
                  · by_cases hd2 : d=2
                    · simp only [hd2,if_true]
                      cases hs : step g ((scan g old old.player)[k]?.getD default).fst ((((scan g old old.player)[k]?.getD default).snd.fst+2)%4) with
                      | none => rfl
                      | some z =>
                        rcases z with ⟨a,ah⟩
                        unfold carryComplete
                        cases hz : sweepApply g r.snd ((scan g old old.player)[k]?.getD default).fst b [⟨some ((scan g old old.player)[k]?.getD default).fst,none,0,0⟩,⟨some b,some ah,1,1⟩] with
                        | none => simp only [hz]
                        | some z => cases z; simp only [hz]
                    · simp only [hd2,if_false]
                      cases hs : g.sweep old.player ((old.cells[old.player]!.h+d)%4) old.cells[old.player]!.h (k+1) with
                      | none => rfl
                      | some ev =>
                        unfold carryComplete
                        cases hz : sweepApply g r.snd ((scan g old old.player)[k]?.getD default).fst b ev with
                        | none => simp only [hz]
                        | some z => cases z; simp only [hz]
            · simp [hz]
      · simp [hg,hp,bind,Except.bind,Pure.pure,Except.pure]
        by_cases he : enemy old.cells[q]!.id=true
        · simp [he]; split <;> rfl
        · simp [he]
          by_cases hz : old.cells[q]!.id=0
          · simp [hz]
            by_cases hd : d=0
            · simp [hd]
            · simp [hd]
              apply finish_forIn_congr
              intro k r
              unfold carryEntry
              cases ht : (ray g q ((td+4-d)%4))[k]? with
              | none => rfl
              | some z =>
                rcases z with ⟨b,bh⟩
                simp only [ht]
                split
                · rfl
                · by_cases hd2 : d=2
                  · simp only [hd2,if_true]
                    cases hs : step g ((scan g old old.player)[k]?.getD default).fst ((((scan g old old.player)[k]?.getD default).snd.fst+2)%4) with
                    | none => rfl
                    | some z =>
                      rcases z with ⟨a,ah⟩
                      unfold carryComplete
                      cases hz : sweepApply g r.snd ((scan g old old.player)[k]?.getD default).fst b [⟨some ((scan g old old.player)[k]?.getD default).fst,none,0,0⟩,⟨some b,some ah,1,1⟩] with
                      | none => simp only [hz]
                      | some z => cases z; simp only [hz]
                  · simp only [hd2,if_false]
                    cases hs : g.sweep old.player ((old.cells[old.player]!.h+d)%4) old.cells[old.player]!.h (k+1) with
                    | none => rfl
                    | some ev =>
                      unfold carryComplete
                      cases hz : sweepApply g r.snd ((scan g old old.player)[k]?.getD default).fst b ev with
                      | none => simp only [hz]
                      | some z => cases z; simp only [hz]
          · simp [hz]

end HyperbolicBugma.TransitionFrame
