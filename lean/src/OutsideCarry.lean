import OutsideSweep
import TransitionFrame

namespace HyperbolicBugma.OutsideCarry
open HyperbolicBugma.Game HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep
open HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame

def stepAcc : ForInStep CarryAcc→CarryAcc
  | .done a=>a
  | .yield a=>a

def completeCheck (R : Nat→Bool) (g : Geometry) (a b : Nat)
    (r : CarryAcc) (es : List Event) : Bool :=
  R a && R b && sweepCheck R g a (eventGroups es) (initialAcc r.snd)

/-- A successful carrier sweep either commits the target heart within
    its region, or leaves the original board unchanged on rollback. -/
theorem complete_preserves {R : Nat→Bool} {g : Geometry}
    {a b bh id k : Nat} {stack : List (Nat×Nat×Nat)}
    {r : CarryAcc} {es : List Event} {u : ForInStep CarryAcc}
    (hc : completeCheck R g a b r es=true)
    (h : carryComplete g stack k r a b bh id es=.ok u) :
    StableOutside (fun q=>R q=true) r.snd (stepAcc u).snd := by
  simp only [completeCheck,Bool.and_eq_true] at hc
  unfold carryComplete at h
  cases hs : sweepApply g r.snd a b es with
  | none =>
    simp only [hs,Except.ok.injEq] at h
    subst u
    exact stable_refl _ _
  | some z =>
    rcases z with ⟨trial,pushed⟩
    have hsw := sweep_preserves (sweepCheck_sound hc.2) hs
    have hw : StableOutside (fun q=>R q=true) trial (write trial b id bh) :=
      ⟨write_preserves hc.1.2,rfl⟩
    have hcl : StableOutside (fun q=>R q=true) (write trial b id bh) (clear (write trial b id bh) a) :=
      ⟨clear_preserves hc.1.1,rfl⟩
    have hf := stable_trans hsw (stable_trans hw hcl)
    simp only [hs] at h
    split at h <;> (simp only [Except.ok.injEq] at h; subst u; exact hf)

/-- One check for every carrier iteration which the actual rule consumes.
    A failed guard (already displaced, wrong identity or heading) is a
    successful rollback/stop and performs no writes. Missing geometry
    is an error and is explicitly rejected by this checker. -/
def entryCheck (R : Nat→Bool) (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (k : Nat) (r : CarryAcc) : Bool :=
  let a := (stack[k]?.getD default).fst
  let ah := (stack[k]?.getD default).snd.fst
  let id := (stack[k]?.getD default).snd.snd
  match targets[k]? with
  | none=>true
  | some (b,bh)=>
    if (a∈r.fst ∨ r.snd.cells[a]!.id≠id) ∨ r.snd.cells[a]!.h≠ah then true
    else if d=2 then
      match step g a ((ah+2)%4) with
      | none=>false
      | some (_,hd)=>completeCheck R g a b r [⟨some a,none,0,0⟩,⟨some b,some hd,1,1⟩]
    else match g.sweep p port h (k+1) with
      | none=>false
      | some es=>completeCheck R g a b r es

theorem entry_preserves {R : Nat→Bool} {g : Geometry} {p port h d k : Nat}
    {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)}
    {r : CarryAcc} {u : ForInStep CarryAcc}
    (hc : entryCheck R g p port h d stack targets k r=true)
    (he : carryEntry g p port h d stack targets k r=.ok u) :
    StableOutside (fun q=>R q=true) r.snd (stepAcc u).snd := by
  unfold entryCheck at hc
  unfold carryEntry at he
  cases ht : targets[k]? with
  | none =>
    simp [ht] at he
    subst u
    exact stable_refl _ _
  | some z =>
    rcases z with ⟨b,bh⟩
    simp only [ht] at hc he
    by_cases hg : (((stack[k]?.getD default).fst∈r.fst ∨
        r.snd.cells[(stack[k]?.getD default).fst]!.id≠(stack[k]?.getD default).snd.snd) ∨
        r.snd.cells[(stack[k]?.getD default).fst]!.h≠(stack[k]?.getD default).snd.fst)
    · simp [hg] at he
      subst u
      exact stable_refl _ _
    · simp only [hg,if_false] at hc he
      by_cases hd : d=2
      · simp only [hd,if_true] at hc he
        cases hs : step g (stack[k]?.getD default).fst (((stack[k]?.getD default).snd.fst+2)%4) with
        | none => simp [hs] at hc
        | some z =>
          rcases z with ⟨q,dh⟩
          simp only [hs] at hc he
          exact complete_preserves hc he
      · simp only [hd,if_false] at hc he
        cases hs : g.sweep p port h (k+1) with
        | none => simp [hs] at hc
        | some es =>
          simp only [hs] at hc he
          exact complete_preserves hc he

def loopCheck (R : Nat→Bool) (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) : List Nat→CarryAcc→Bool
  | [],_=>true
  | k::ks,r=>
    entryCheck R g p port h d stack targets k r &&
    match carryEntry g p port h d stack targets k r with
    | .error _=>false
    | .ok (.done _)=>true
    | .ok (.yield u)=>loopCheck R g p port h d stack targets ks u

theorem loop_preserves {R : Nat→Bool} {g : Geometry} {p port h d : Nat}
    {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)}
    {ks : List Nat} {r u : CarryAcc}
    (hc : loopCheck R g p port h d stack targets ks r=true)
    (he : carryLoop g p port h d stack targets ks r=.ok u) :
    StableOutside (fun q=>R q=true) r.snd u.snd := by
  induction ks generalizing r with
  | nil =>
    cases he
    exact stable_refl _ _
  | cons k ks ih =>
    simp only [loopCheck,Bool.and_eq_true] at hc
    simp only [carryLoop] at he
    cases hentry : carryEntry g p port h d stack targets k r with
    | error e => simp [hentry] at hc
    | ok z =>
      have hr := entry_preserves hc.1 hentry
      cases z with
      | done v =>
        simp [hentry,bind,Except.bind,Pure.pure,Except.pure] at he
        subst u
        exact hr
      | yield v =>
        have hc' : loopCheck R g p port h d stack targets ks v=true := by
          simpa [hentry] using hc.2
        have he' : carryLoop g p port h d stack targets ks v=.ok u := by
          simpa [hentry,bind,Except.bind] using he
        exact stable_trans hr (ih hc' he')

end HyperbolicBugma.OutsideCarry
