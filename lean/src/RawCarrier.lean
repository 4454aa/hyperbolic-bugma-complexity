import TransitionBridge
import EmptySweepExact
import EmptyPushLocal

namespace HyperbolicBugma.RawCarrier
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.EmptyPushLocal

/-- Separate the action phase from the global settlement. This corresponds
to the source observer's action-only footprint. -/
def rawAfterPush (g : Geometry) (p h q td d : Nat) (stack : List (Nat×Nat×Nat))
    (s : State) : Except String (Option State) := do
  if enemy s.cells[q]!.id then
    let id := s.cells[q]!.id
    let s := damage g s q
    let s := if id==11 then damage g s p else s
    return some s
  else if s.cells[q]!.id==0 then
    let nh := (td+4-d)%4
    let s := {write (clear s p) q 1 nh with player:=q}
    if d==0 then return some s
    else
      let r ← carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],s⟩
      return some r.snd
  else return none

def rawTransition (g : Geometry) (s : State) (d : Nat) : Except String (Option State) :=
  if s.status != 0 || d≥4 then .ok none else
  match step g s.player ((s.cells[s.player]!.h+d)%4) with
  | none=>.ok none
  | some (q,td)=>match beginPush g s q td with
    | none=>.ok none
    | some t=>rawAfterPush g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

theorem afterPush_raw (g : Geometry) (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s : State) :
    afterPush g p h q td d stack s = (rawAfterPush g p h q td d stack s).map (Option.map (finish g)) := by
  unfold afterPush rawAfterPush
  by_cases he : enemy s.cells[q]!.id=true
  · simp [he,Pure.pure,Except.pure,Except.map]
  · simp only [he,Bool.false_eq_true,if_false]
    by_cases hz : s.cells[q]!.id=0
    · simp only [hz,beq_iff_eq,if_true]
      by_cases hd : d=0
      · simp [hd,Pure.pure,Except.pure,Except.map]
      · simp only [hd,if_false]
        cases hc : carryLoop g p ((h+d)%4) h d stack (ray g q ((td+4-d)%4))
          (List.range' 0 stack.length) ⟨[],{write (clear s p) q 1 ((td+4-d)%4) with player:=q}⟩
          <;> simp [hc,bind,Except.bind,Pure.pure,Except.pure,Except.map]
    · simp [hz,Pure.pure,Except.pure,Except.map]

theorem transition_raw (g : Geometry) (s : State) (d : Nat) :
    transition g s d=(rawTransition g s d).map (Option.map (finish g)) := by
  rw [transition_mod]
  unfold transitionMod rawTransition
  by_cases hs : (s.status != 0 || decide (d≥4))=true
  · simp [hs,Except.map]
  · simp only [hs,if_false]
    cases hq : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>rfl
    | some x=>
      rcases x with ⟨q,td⟩
      cases ht : beginPush g s q td with
      | none=>simp [ht,Except.map]
      | some t=>simpa [ht] using afterPush_raw g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

/-- State immediately after the hero leaves its old cell. -/
def movedHero (s : State) (p q nh : Nat) : State :=
  {write (clear s p) q 1 nh with player:=q}

def movedHeart (s : State) (a b bh : Nat) : State := clear (write s b 103 bh) a

theorem carry_single_fail (g : Geometry) (p port h d a ah : Nat)
    (s : State) (ht : (ray g p h)[0]?=none) :
    carryLoop g p port h d [(a,ah,103)] (ray g p h) [0] ⟨[],s⟩=.ok ⟨[],s⟩ := by
  simp [carryLoop,carryEntry,ht,bind,Except.bind,Pure.pure,Except.pure]

/-- A single carrier item never enters the multi-heart rescan branch. -/
theorem carryComplete_single (g : Geometry) (s : State) (a ah b bh : Nat)
    (es : List Event) (hn : ∀ ev∈es,noOtherHeart s a ev) :
    carryComplete g [(a,ah,103)] 0 ⟨[],s⟩ a b bh 103 es =
    if es.all (safeEvent s a) && s.cells[b]!.id==0 then
      .ok (.yield ⟨[],movedHeart s a b bh⟩)
    else .ok (.done ⟨[],s⟩) := by
  unfold carryComplete
  rw [empty_sweep_exact g s a b es hn]
  by_cases he : (es.all (safeEvent s a) && s.cells[b]!.id==0)=true <;> simp [he,movedHeart]

/-- When the target ray exists and its one original heart was not
damaged or displaced, a lateral sweep reduces to the exact contact predicate. -/
theorem carry_single_side (g : Geometry) (p port h d a ah b bh : Nat)
    (s : State) (targets : List (Nat×Nat)) (es : List Event)
    (hd : d≠2) (ht : targets[0]?=some (b,bh))
    (ha : s.cells[a]!.id=103) (hh : s.cells[a]!.h=ah)
    (hgeom : g.sweep p port h 1=some es) (hn : ∀ ev∈es,noOtherHeart s a ev) :
    carryLoop g p port h d [(a,ah,103)] targets [0] ⟨[],s⟩ =
    if es.all (safeEvent s a) && s.cells[b]!.id==0 then .ok ⟨[],movedHeart s a b bh⟩
    else .ok ⟨[],s⟩ := by
  simp only [carryLoop,carryEntry,ht,List.getElem?_cons_zero,Option.getD_some,Prod.fst,
    Prod.snd,MProd.fst,MProd.snd,List.not_mem_nil,ha,hh,ne_eq,not_true_eq_false,
    false_or,if_false,hd,hgeom]
  rw [carryComplete_single g s a ah b bh es hn]
  by_cases he : (es.all (safeEvent s a) && s.cells[b]!.id==0)=true <;>
    simp [he,carryLoop,bind,Except.bind,Pure.pure,Except.pure]

theorem carry_single_axial (g : Geometry) (p port h a ah b bh q hd : Nat)
    (s : State) (targets : List (Nat×Nat)) (ht : targets[0]?=some (b,bh))
    (ha : s.cells[a]!.id=103) (hh : s.cells[a]!.h=ah)
    (hstep : step g a ((ah+2)%4)=some (q,hd)) (hb : s.cells[b]!.id=0) :
    carryLoop g p port h 2 [(a,ah,103)] targets [0] ⟨[],s⟩=.ok ⟨[],movedHeart s a b bh⟩ := by
  let es : List Event := [⟨some a,none,0,0⟩,⟨some b,some hd,1,1⟩]
  have hn : ∀ ev∈es,noOtherHeart s a ev := by
    intro ev hm x hx hne
    simp [es] at hm
    rcases hm with rfl|rfl
    · simp at hx
      exact False.elim (hne hx.symm)
    · simp at hx
      subst x
      simp [hb,heart]
  have hsafe : es.all (safeEvent s a)=true := by simp [es,safeEvent,hb]
  simp only [carryLoop,carryEntry,ht,List.getElem?_cons_zero,Option.getD_some,Prod.fst,
    Prod.snd,MProd.fst,MProd.snd,List.not_mem_nil,ha,hh,ne_eq,not_true_eq_false,
    false_or,if_false,if_true,hstep]
  change (carryComplete g [(a,ah,103)] 0 ⟨[],s⟩ a b bh 103 es >>= _) = _
  rw [carryComplete_single g s a ah b bh es hn]
  simp [hsafe,hb,carryLoop,bind,Except.bind,Pure.pure,Except.pure]

end HyperbolicBugma.RawCarrier
