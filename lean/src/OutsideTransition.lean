import OutsideCarry
import TransitionBridge

namespace HyperbolicBugma.OutsideTransition
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.OutsideBasic
open HyperbolicBugma.OutsideSweep HyperbolicBugma.OutsideCarry
open HyperbolicBugma.FinishFrame HyperbolicBugma.TransitionFrame

def damageCheck (R : Nat→Bool) (g : Geometry) (s : State) (p : Nat) : Bool :=
  R p && (scan g s p).all (fun m=>R m.1)

theorem damageCheck_sound {R : Nat→Bool} {g : Geometry} {s : State} {p : Nat}
    (h : damageCheck R g s p=true) :
    Outside (fun q=>R q=true) s (damage g s p) := by
  simp only [damageCheck,Bool.and_eq_true] at h
  exact damage_preserves h.1 (fun q hq=>List.all_eq_true.mp h.2 q hq)

def finishCheck (R : Nat→Bool) (g : Geometry) (s : State) : Bool :=
  R s.player && (allIndices s).all (fun q=>!(enemy s.cells[q]!.id) ||
    !(scan g s q).isEmpty)

theorem finishCheck_sound {R : Nat→Bool} {g : Geometry} {s : State}
    (h : finishCheck R g s=true) :
    Outside (fun q=>R q=true) s (finish g s) := by
  simp only [finishCheck,Bool.and_eq_true] at h
  apply finish_preserves _ h.1
  intro q hq he
  have hh := List.all_eq_true.mp h.2 q hq
  simpa [he] using hh

def beginCheck (R : Nat→Bool) (g : Geometry) (s : State) (q td : Nat) : Bool :=
  if heart s.cells[q]!.id then
    match pushPlan g s q td with
    | none=>true
    | some ms=>movesCheck R ms
  else true

theorem beginCheck_sound {R : Nat→Bool} {g : Geometry} {s t : State} {q td : Nat}
    (hc : beginCheck R g s q td=true)
    (h : beginPush g s q td=some t) :
    Outside (fun p=>R p=true) s t := by
  unfold beginCheck at hc
  unfold beginPush at h
  by_cases he : heart s.cells[q]!.id=true
  · simp only [he,if_true] at hc h
    cases hs : pushPlan g s q td with
    | none=> simp [hs] at h
    | some ms=>
      simp only [hs] at hc
      simp [hs] at h
      subst t
      exact commit_preserves (movesCheck_sound hc)
  · simp [he] at h
    subst t
    exact OutsideBasic.refl _ _

/-- The lifted original rule split in TransitionBridge provides an exact
    executable check of all writes performed by a raw direction, including
    mutually attacking monsters, both forms of carrying, simultaneous
    contacts, discarded trials and global settlement of the live sentinel.
    Checks run on the actual states reached by earlier suboperations. -/
def afterCheck (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  if enemy s.cells[q]!.id then
    let t:=damage g s q
    damageCheck R g s q &&
      (if s.cells[q]!.id==11 then damageCheck R g t p && finishCheck R g (damage g t p)
       else finishCheck R g t)
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t:={write (clear s p) q 1 nh with player:=q}
    R p && R q &&
      (if d==0 then finishCheck R g t
       else
         let targets:=ray g q nh
         let ks:=List.range' 0 stack.length
         let r : CarryAcc := ⟨[],t⟩
         loopCheck R g p ((h+d)%4) h d stack targets ks r &&
         match carryLoop g p ((h+d)%4) h d stack targets ks r with
         | .error _=>false
         | .ok v=>finishCheck R g v.snd)
  else true

theorem afterCheck_sound {R : Nat→Bool} {g : Geometry} {p h q td d : Nat}
    {stack : List (Nat×Nat×Nat)} {s t : State}
    (hc : afterCheck R g p h q td d stack s=true)
    (he : afterPush g p h q td d stack s=.ok (some t)) :
    Outside (fun i=>R i=true) s t := by
  unfold afterCheck at hc
  unfold afterPush at he
  by_cases hen : enemy s.cells[q]!.id=true
  · simp only [hen,if_true,Bool.and_eq_true] at hc he
    have hd := damageCheck_sound hc.1
    by_cases hid : s.cells[q]!.id=11
    · simp [hid,bind,Except.bind,Pure.pure,Except.pure,Bool.and_eq_true] at hc he
      subst t
      exact OutsideBasic.trans hd (OutsideBasic.trans (damageCheck_sound hc.2.1) (finishCheck_sound hc.2.2))
    · simp [hid,bind,Except.bind,Pure.pure,Except.pure] at hc he
      subst t
      exact OutsideBasic.trans hd (finishCheck_sound hc.2)
  · simp only [hen,if_false] at hc he
    by_cases hz : s.cells[q]!.id=0
    · simp only [hz,beq_self_eq_true,if_true,Bool.and_eq_true,Bool.false_eq_true,if_false] at hc he
      have hmv : Outside (fun i=>R i=true) s {write (clear s p) q 1 ((td+4-d)%4) with player:=q} :=
        OutsideBasic.trans (clear_preserves hc.1.1)
          (OutsideBasic.trans (write_preserves hc.1.2) (player_update _ _ _))
      by_cases hd : d=0
      · subst d
        simp [bind,Except.bind,Pure.pure,Except.pure] at hc he
        subst t
        have hmv' : Outside (fun i=>R i=true) s {write (clear s p) q 1 (td%4) with player:=q} := by simpa using hmv
        exact OutsideBasic.trans hmv' (finishCheck_sound hc.2)
      · simp only [beq_iff_eq,hd,if_false,Bool.and_eq_true,Bool.false_eq_true] at hc he
        let moved : State := {write (clear s p) q 1 ((td+4-d)%4) with player:=q}
        let ks := List.range' 0 stack.length
        let targets := ray g q ((td+4-d)%4)
        let r : CarryAcc := ⟨[],moved⟩
        cases hl : carryLoop g p ((h+d)%4) h d stack targets ks r with
        | error e=>
          have hbad : false=true := by simpa [hl,targets,ks,r,moved] using hc.2.2
          contradiction
        | ok v=>
          have hlc : loopCheck R g p ((h+d)%4) h d stack targets ks r=true := hc.2.1
          have hfin : finishCheck R g v.snd=true := by simpa [hl,targets,ks,r,moved] using hc.2.2
          have ht : finish g v.snd=t := by
            simpa [hl,targets,ks,r,moved,bind,Except.bind,Pure.pure,Except.pure] using he
          subst t
          exact OutsideBasic.trans hmv (OutsideBasic.trans (loop_preserves hlc hl).1 (finishCheck_sound hfin))
    · simp [hz,bind,Except.bind,Pure.pure,Except.pure] at he

def actionCheck (R : Nat→Bool) (g : Geometry) (s : State) (d : Nat) : Bool :=
  if s.status != 0 || d≥4 then true else
  match step g s.player ((s.cells[s.player]!.h+d)%4) with
  | none=>true
  | some (q,td)=>
    beginCheck R g s q td &&
    match beginPush g s q td with
    | none=>true
    | some t=>afterCheck R g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

theorem raw_action_preserves {R : Nat→Bool} {g : Geometry} {s t : State} {d : Nat}
    (hc : actionCheck R g s d=true) (h : transition g s d=.ok (some t)) :
    Outside (fun p=>R p=true) s t := by
  rw [transition_mod] at h
  unfold actionCheck at hc
  unfold transitionMod at h
  by_cases hstat : (s.status != 0 || decide (d≥4))=true
  · simp [hstat] at h
  · simp only [hstat,Bool.false_eq_true,if_false] at hc h
    cases hs : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none => simp [hs] at h
    | some z =>
      rcases z with ⟨q,td⟩
      simp only [hs,Bool.and_eq_true] at hc h
      cases hb : beginPush g s q td with
      | none=>simp [hb] at h
      | some u=>
        simp only [hb,Bool.and_eq_true] at hc h
        exact OutsideBasic.trans (beginCheck_sound hc.1 hb) (afterCheck_sound hc.2 h)

end HyperbolicBugma.OutsideTransition
