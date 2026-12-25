import TransitionFrame
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.SweepFrame
open HyperbolicBugma.PushFrame (heading)

def carryAccRel (R : Nat→Prop) (f off : Nat→Nat) (r u : CarryAcc) : Prop :=
  related R f off r.snd u.snd ∧ u.fst=r.fst.map f

def carryStepRel (R : Nat→Prop) (f off : Nat→Nat) :
    Except String (ForInStep CarryAcc) → Except String (ForInStep CarryAcc) → Prop
  | .error e,.error e' => e=e'
  | .ok (.done r),.ok (.done u) => carryAccRel R f off r u
  | .ok (.yield r),.ok (.yield u) => carryAccRel R f off r u
  | _,_ => False

def carryResultRel (R : Nat→Prop) (f off : Nat→Nat) :
    Except String CarryAcc → Except String CarryAcc → Prop
  | .error e,.error e' => e=e'
  | .ok r,.ok u => carryAccRel R f off r u
  | _,_ => False

theorem carryComplete_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {stack stack' : List (Nat×Nat×Nat)} {a b bh id k : Nat} {r u : CarryAcc}
    {es : List Event}
    (hf : ∀ x y, f x=f y→x=y) (hm : carryAccRel R f off r u)
    (ha : R a) (hb : R b) (hlen : stack'.length=stack.length)
    (hscan : ∀ s t, related R f off s t → (scan g' t t.player).length=(scan g s s.player).length)
    (he : ∀ group∈eventGroups es,eventsIn R group)
    (hg : ∀ group∈eventGroups es,groupAgreement R g g' f off a group) :
    carryStepRel R f off (carryComplete g stack k r a b bh id es)
      (carryComplete g' stack' k u (f a) (f b) (heading off b bh) id (es.map (mapEvent f off))) := by
  have hs := sweep_commutes hf hm.1 hb he hg
  have hinj : injectOn R f := by intro x y hx hy hxy; exact hf x y hxy
  unfold carryComplete
  cases h1 : sweepApply g r.snd a b es with
  | none =>
    cases h2 : sweepApply g' u.snd (f a) (f b) (es.map (mapEvent f off)) with
    | none => exact hm
    | some z => simp [h1,h2,groupRelated] at hs
  | some z =>
    rcases z with ⟨s,ms⟩
    cases h2 : sweepApply g' u.snd (f a) (f b) (es.map (mapEvent f off)) with
    | none => simp [h1,h2,groupRelated] at hs
    | some z =>
      rcases z with ⟨t,ns⟩
      have hh : related R f off s t ∧ ns=ms.map f := by simpa [h1,h2,groupRelated] using hs
      have hnew := related_clear (related_write hh.1 hinj (id:=id) (h:=bh) hb) hinj ha
      simp only [hlen,hscan _ _ hnew]
      have hout : carryAccRel R f off ⟨r.fst++ms,clear (write s b id bh) a⟩
          ⟨u.fst++ns,clear (write t (f b) id (heading off b bh)) (f a)⟩ :=
        ⟨hnew, by simp [hm.2,hh.2,List.map_append]⟩
      split <;> exact hout

/-- The original carrier passes its accumulated state from one contact step
into the next. A per-entry simulation, including error/rollback and early
break, suffices to simulate the entire finite carrier loop. -/
theorem carryLoop_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {p p' port port' h h' d : Nat} {stack stack' : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {ks : List Nat} {r u : CarryAcc}
    (hm : carryAccRel R f off r u)
    (he : ∀ k∈ks,∀ r u,carryAccRel R f off r u→
      carryStepRel R f off (carryEntry g p port h d stack targets k r)
        (carryEntry g' p' port' h' d stack' targets' k u)) :
    carryResultRel R f off (carryLoop g p port h d stack targets ks r)
      (carryLoop g' p' port' h' d stack' targets' ks u) := by
  induction ks generalizing r u with
  | nil => exact hm
  | cons k ks ih =>
    have hk := he k (by simp) r u hm
    have ht : ∀ j∈ks,∀ r u,carryAccRel R f off r u→
        carryStepRel R f off (carryEntry g p port h d stack targets j r)
          (carryEntry g' p' port' h' d stack' targets' j u) :=
      fun j hj=>he j (by simp [hj])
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
            exact ih hab ht

end HyperbolicBugma.TransitionFrame
