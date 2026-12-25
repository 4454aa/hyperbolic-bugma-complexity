import TransitionBridge
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.ScanFrame (relabelHearts)

/-- A contract is checked only on the two genuine execution traces.
The successor contract is used solely when both executions yield. -/
def CarryLocal (R : Nat→Prop) (f off : Nat→Nat)
    (E E' : Nat→CarryAcc→Except String (ForInStep CarryAcc)) :
    List Nat→CarryAcc→CarryAcc→Prop
  | [],_,_=>True
  | k::ks,r,u=>carryStepRel R f off (E k r) (E' k u) ∧
    ∀ a b,E k r=.ok (.yield a)→E' k u=.ok (.yield b)→CarryLocal R f off E E' ks a b

theorem carryLoop_local {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {p p' port port' h h' d : Nat} {stack stack' : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {ks : List Nat} {r u : CarryAcc}
    (hm : carryAccRel R f off r u)
    (he : CarryLocal R f off (carryEntry g p port h d stack targets)
      (carryEntry g' p' port' h' d stack' targets') ks r u) :
    carryResultRel R f off (carryLoop g p port h d stack targets ks r)
      (carryLoop g' p' port' h' d stack' targets' ks u) := by
  induction ks generalizing r u with
  | nil=>exact hm
  | cons k ks ih=>
    have hk:=he.1
    simp only [carryLoop]
    cases h1 : carryEntry g p port h d stack targets k r with
    | error e =>
      cases h2 : carryEntry g' p' port' h' d stack' targets' k u with
      | error e' => simpa [h1,h2,carryStepRel,bind,Except.bind,carryResultRel] using hk
      | ok a => cases a <;> simp [h1,h2,carryStepRel] at hk
    | ok a =>
      cases h2 : carryEntry g' p' port' h' d stack' targets' k u with
      | error e => cases a <;> simp [h1,h2,carryStepRel] at hk
      | ok b =>
        cases a with
        | done a =>
          cases b with
          | done b => simpa [h1,h2,carryStepRel,bind,Except.bind,Pure.pure,Except.pure,carryResultRel] using hk
          | yield b => simp [h1,h2,carryStepRel] at hk
        | yield a =>
          cases b with
          | done b => simp [h1,h2,carryStepRel] at hk
          | yield b =>
            have hab : carryAccRel R f off a b := by simpa [h1,h2,carryStepRel] using hk
            exact ih hab (he.2 a b h1 h2)

theorem finish_carry_local {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {a b : Except String CarryAcc}
    (hm : carryResultRel R f off a b)
    (hfinish : ∀ r u,a=.ok r→b=.ok u→related R f off (finish g r.snd) (finish g' u.snd)) :
    transitionResultRel R f off ((fun x=>some (finish g x.snd)) <$> a)
      ((fun x=>some (finish g' x.snd)) <$> b) := by
  cases a with
  | error e =>
    cases b with
    | error e' => exact hm
    | ok t => exact False.elim hm
  | ok r =>
    cases b with
    | error e => exact False.elim hm
    | ok u => exact hfinish r u rfl rfl

def afterMove (p q nh : Nat) (s : State) : State := {write (clear s p) q 1 nh with player:=q}

def TailLocal (R : Nat→Prop) (f off : Nat→Nat) (g g' : Geometry)
    (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s t : State) : Prop :=
  if enemy s.cells[q]!.id then
    let a:=damage g s q
    let b:=damage g' t (f q)
    related R f off a b ∧
      if s.cells[q]!.id==11 then
        related R f off (damage g a p) (damage g' b (f p)) ∧
          related R f off (finish g (damage g a p)) (finish g' (damage g' b (f p)))
      else related R f off (finish g a) (finish g' b)
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let s':=afterMove p q nh s
    let t':=afterMove (f p) (f q) (heading off q nh) t
    if d==0 then related R f off (finish g s') (finish g' t')
    else
      let stack':=relabelHearts f (heading off) stack
      let targets:=ray g q nh
      let targets':=ray g' (f q) (heading off q nh)
      let E:=carryEntry g p ((h+d)%4) h d stack targets
      let E':=carryEntry g' (f p) ((heading off p h+d)%4) (heading off p h) d stack' targets'
      let ks:=List.range' 0 stack.length
      let a : CarryAcc:=⟨[],s'⟩
      let b : CarryAcc:=⟨[],t'⟩
      CarryLocal R f off E E' ks a b ∧
      ∀ r u,carryLoop g p ((h+d)%4) h d stack targets ks a=.ok r→
        carryLoop g' (f p) ((heading off p h+d)%4) (heading off p h) d stack' targets' ks b=.ok u→
          related R f off (finish g r.snd) (finish g' u.snd)
  else True

theorem afterPush_local {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y) (hm : related R f off s t)
    (hp : R p) (hq : R q) (hd : d<4) (htd : td<4)
    (hl : TailLocal R f off g g' p h q td d stack s t) :
    transitionResultRel R f off (afterPush g p h q td d stack s)
      (afterPush g' (f p) (heading off p h) (f q) (heading off q td) d (relabelHearts f (heading off) stack) t) := by
  have hinj : injectOn R f := fun hp hq he=>hf _ _ he
  have hi : t.cells[f q]!.id=s.cells[q]!.id := by simp [(hm.1 q hq).2.2,mapEntity]
  have hh : (heading off q td+4-d)%4=heading off q ((td+4-d)%4) := by unfold heading; omega
  unfold afterPush
  rw [hi]
  unfold TailLocal at hl
  by_cases he : enemy s.cells[q]!.id=true
  · simp only [he,if_true] at hl ⊢
    by_cases hid : s.cells[q]!.id=11
    · simp [hid,Pure.pure,Except.pure,transitionResultRel] at hl ⊢
      exact hl.2.2
    · simp [hid,Pure.pure,Except.pure,transitionResultRel] at hl ⊢
      exact hl.2
  · simp only [he,Bool.false_eq_true,if_false] at hl ⊢
    by_cases hz : s.cells[q]!.id=0
    · simp only [hz,beq_self_eq_true,if_true,hh] at hl ⊢
      have hnew := related_write (related_clear hm hinj hp) hinj (id:=1) (h:=(td+4-d)%4) hq
      let s' := afterMove p q ((td+4-d)%4) s
      let t' := afterMove (f p) (f q) (heading off q ((td+4-d)%4)) t
      have hn : related R f off s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
      by_cases hd0 : d=0
      · simp only [hd0,beq_self_eq_true,if_true] at hl
        simp [hd0,Pure.pure,Except.pure,transitionResultRel]
        simpa [afterMove,hd0] using hl
      · have hd0' : (d==0)=false := by simpa using hd0
        simp only [hd0',if_false,Bool.false_eq_true] at hl
        simp only [hd0,beq_iff_eq,if_false,relabelHearts,List.length_map]
        have hinit : carryAccRel R f off ⟨[],s'⟩ ⟨[],t'⟩ := ⟨hn,rfl⟩
        have hloop := carryLoop_local hinit hl.1
        exact finish_carry_local hloop hl.2
    · simp [hz,Pure.pure,Except.pure,transitionResultRel]

/-- The complete action now assumes only concrete consumed-tail data, no
quantification over unrelated or unreachable intermediary states. -/
theorem transition_local {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {s t : State} {d : Nat} (hf : ∀ x y,f x=f y→x=y) (hm : related R f off s t)
    (hp : R s.player) (hplayer : s.cells[s.player]!.id=1)
    (hstep : step g' (f s.player) ((heading off s.player s.cells[s.player]!.h+d)%4)=
      (step g s.player ((s.cells[s.player]!.h+d)%4)).map (fun (q,td)=>(f q,heading off q td)))
    (hscan : scan g' t (f s.player)=relabelHearts f (heading off) (scan g s s.player))
    (hcontract : ∀ q td,step g s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)→
      R q ∧ td<4 ∧
      (pushPlan g' t (f q) (heading off q td)=(pushPlan g s q td).map (relabel f off)) ∧
      (∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1 ∧ R m.2.1) ∧
      (∀ a b,beginPush g s q td=some a→beginPush g' t (f q) (heading off q td)=some b→
        TailLocal R f off g g' s.player s.cells[s.player]!.h q td d (scan g s s.player) a b)) :
    transitionResultRel R f off (transition g s d) (transition g' t d) := by
  have hhead : t.cells[f s.player]!.h=heading off s.player s.cells[s.player]!.h := by
    simp [(hm.1 s.player hp).2.2,mapEntity,hplayer]
  rw [transition_mod,transition_mod]
  unfold transitionMod
  rw [hm.2.1,hm.2.2,hhead,hstep,hscan]
  by_cases hs : (s.status != 0 || decide (d≥4))=true
  · simp [hs,transitionResultRel]
  · have hd : d<4 := by simp at hs; omega
    simp only [hs,if_false]
    cases he : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>trivial
    | some z=>
      rcases z with ⟨q,td⟩
      obtain ⟨hq,htd,hpush,hpaths,htail⟩ := hcontract q td he
      have hinit := beginPush_commutes hf hm hq hpush hpaths
      simp only [Option.map_some,Bool.false_eq_true,if_false]
      cases hi : beginPush g s q td with
      | none=>
        cases hj : beginPush g' t (f q) (heading off q td) with
        | none=>simp [hi,hj,transitionResultRel]
        | some b=>simp [hi,hj,initialPushRel] at hinit
      | some a=>
        cases hj : beginPush g' t (f q) (heading off q td) with
        | none=>simp [hi,hj,initialPushRel] at hinit
        | some b=>
          have hrel : related R f off a b := by simpa [hi,hj,initialPushRel] using hinit
          simpa [hi,hj] using afterPush_local hf hrel hp hq hd htd (htail a b hi hj)

end HyperbolicBugma.TransitionFrame
