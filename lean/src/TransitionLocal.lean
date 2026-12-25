import CarryEntryFrame
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.ScanFrame (relabelHearts)

def transitionResultRel (R : Nat→Prop) (f off : Nat→Nat) :
    Except String (Option State)→Except String (Option State)→Prop
  | .error e,.error e' => e=e'
  | .ok none,.ok none=>True
  | .ok (some s),.ok (some t)=>related R f off s t
  | _,_=>False

def afterPush (g : Geometry) (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s : State) : Except String (Option State) := do
  if enemy s.cells[q]!.id then
    let id := s.cells[q]!.id
    let s := damage g s q
    let s := if id==11 then damage g s p else s
    return some (finish g s)
  else if s.cells[q]!.id==0 then
    let nh := (td+4-d)%4
    let s := {write (clear s p) q 1 nh with player:=q}
    if d==0 then return some (finish g s)
    else
      let r ← carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],s⟩
      return some (finish g r.snd)
  else return none

theorem finish_carry_rel {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {a b : Except String CarryAcc}
    (hm : carryResultRel R f off a b)
    (hfinish : ∀ s t,related R f off s t→related R f off (finish g s) (finish g' t)) :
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
    | ok u => exact hfinish _ _ hm.1

/-- Simulation of the whole tail of an original action after the initial
push: direct attack and possible mutual damage, moving player, every
carrier contact, and the final settlement. Each premise is a specific
local subroutine's geometry or read/write relation. -/
theorem afterPush_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y) (hm : related R f off s t)
    (hp : R p) (hq : R q) (hd : d<4) (htd : td<4)
    (hdamage : ∀ s t,related R f off s t→∀ a,a=p∨a=q→related R f off (damage g s a) (damage g' t (f a)))
    (hfinish : ∀ s t,related R f off s t→related R f off (finish g s) (finish g' t))
    (hcarry : ∀ k∈List.range' 0 stack.length,∀ r u,carryAccRel R f off r u→
      carryStepRel R f off (carryEntry g p ((h+d)%4) h d stack (ray g q ((td+4-d)%4)) k r)
        (carryEntry g' (f p) ((heading off p h+d)%4) (heading off p h) d
          (relabelHearts f (heading off) stack) (ray g' (f q) (heading off q ((td+4-d)%4))) k u)) :
    transitionResultRel R f off (afterPush g p h q td d stack s)
      (afterPush g' (f p) (heading off p h) (f q) (heading off q td) d (relabelHearts f (heading off) stack) t) := by
  have hinj : injectOn R f := fun hp hq he=>hf _ _ he
  have hi : t.cells[f q]!.id=s.cells[q]!.id := by simp [(hm.1 q hq).2.2,mapEntity]
  have hh : (heading off q td+4-d)%4=heading off q ((td+4-d)%4) := by unfold heading; omega
  unfold afterPush
  rw [hi]
  by_cases he : enemy s.cells[q]!.id=true
  · simp only [he,if_true]
    have hm' := hdamage s t hm q (Or.inr rfl)
    by_cases hid : s.cells[q]!.id=11
    · simp [hid,Pure.pure,Except.pure,transitionResultRel]
      exact hfinish _ _ (hdamage _ _ hm' p (Or.inl rfl))
    · simp [hid,Pure.pure,Except.pure,transitionResultRel]
      exact hfinish _ _ hm'
  · simp only [he,if_false]
    by_cases hz : s.cells[q]!.id=0
    · simp only [hz,beq_self_eq_true,if_true,hh]
      have hnew := related_write (related_clear hm hinj hp) hinj (id:=1) (h:=(td+4-d)%4) hq
      let s' := {write (clear s p) q 1 ((td+4-d)%4) with player:=q}
      let t' := {write (clear t (f p)) (f q) 1 (heading off q ((td+4-d)%4)) with player:=f q}
      have hn : related R f off s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
      by_cases hd0 : d=0
      · simp [hd0,Pure.pure,Except.pure,transitionResultRel]
        simpa [s',t',hd0] using hfinish _ _ hn
      · simp only [hd0,beq_iff_eq,if_false,relabelHearts,List.length_map]
        have hinit : carryAccRel R f off ⟨[],s'⟩ ⟨[],t'⟩ := ⟨hn,rfl⟩
        have hloop := carryLoop_commutes hinit hcarry
        exact finish_carry_rel hloop hfinish
    · simp [hz,Pure.pure,Except.pure,transitionResultRel]

end HyperbolicBugma.TransitionFrame
