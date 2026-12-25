import CarryFrame
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.SweepFrame
open HyperbolicBugma.PushFrame (heading)

def carryGuard (r : CarryAcc) (a ah id : Nat) : Prop :=
  (a∈r.fst ∨ r.snd.cells[a]!.id≠id) ∨ r.snd.cells[a]!.h≠ah

instance (r : CarryAcc) (a ah id : Nat) : Decidable (carryGuard r a ah id) := by unfold carryGuard; infer_instance

theorem carryGuard_match {R : Nat→Prop} {f off : Nat→Nat} {r u : CarryAcc}
    {a ah id : Nat} (hf : ∀ x y, f x=f y→x=y) (hm : carryAccRel R f off r u)
    (ha : R a) (hai : ah<4) (hid : id≠0) (hh : r.snd.cells[a]!.h<4) :
    carryGuard u (f a) (heading off a ah) id ↔ carryGuard r a ah id := by
  have he := (hm.1.1 a ha).2.2
  have hmem : f a∈u.fst ↔ a∈r.fst := by
    rw [hm.2,List.mem_map]
    constructor
    · rintro ⟨j,hj,hja⟩; exact hf j a hja ▸ hj
    · intro h; exact ⟨a,h,rfl⟩
  have hi : u.snd.cells[f a]!.id=r.snd.cells[a]!.id := by simp [he,mapEntity]
  unfold carryGuard
  rw [hmem,hi]
  by_cases hId : r.snd.cells[a]!.id=id
  · have hnon : r.snd.cells[a]!.id≠0 := hId ▸ hid
    have ht : u.snd.cells[f a]!.h=heading off a r.snd.cells[a]!.h := by simp [he,mapEntity,hnon]
    rw [ht]
    have hh' : heading off a r.snd.cells[a]!.h=heading off a ah ↔ r.snd.cells[a]!.h=ah := by
      unfold heading
      omega
    simp [hId,hh']
  · simp [hId]

def eventAgreement (R : Nat→Prop) (f off : Nat→Nat) (g g' : Geometry) (a : Nat) (es : List Event) : Prop :=
  ∀ group∈eventGroups es,eventsIn R group ∧ groupAgreement R g g' f off a group

def axialEvents (a b hd : Nat) : List Event := [⟨some a,none,0,0⟩,⟨some b,some hd,1,1⟩]

theorem axial_events_map (f off : Nat→Nat) (a b hd : Nat) :
    (axialEvents a b hd).map (mapEvent f off)=axialEvents (f a) (f b) (heading off b hd) := rfl

/-- Every case of the original carrier contact is matched, including a missing
ray target, already displaced objects, wrong color/heading, axial and
lateral sweeps, early stopping and accumulated moved cells. The hypotheses
are precisely on the consumed stack, ray and sweep table, not on a global
bijection of the two maps. -/
theorem carryEntry_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {p p' port port' h h' d k a ah id : Nat} {stack stack' : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {r u : CarryAcc}
    (hf : ∀ x y,f x=f y→x=y) (hm : carryAccRel R f off r u)
    (ha : R a) (hah : ah<4) (hid : id≠0) (hh : r.snd.cells[a]!.h<4)
    (hs : stack[k]?=some (a,ah,id))
    (hs' : stack'[k]?=some (f a,heading off a ah,id))
    (hlen : stack'.length=stack.length)
    (ht : targets'[k]?=(targets[k]?).map (fun (b,bh)=>(f b,heading off b bh)))
    (hscan : ∀ s t, related R f off s t → (scan g' t t.player).length=(scan g s s.player).length)
    (hax : ∀ b bh,targets[k]?=some (b,bh)→
      R b ∧ step g' (f a) ((heading off a ah+2)%4) =
        (step g a ((ah+2)%4)).map (fun (q,hd)=>(f q,heading off b hd)) ∧
      ∀ q hd, step g a ((ah+2)%4)=some (q,hd)→eventAgreement R f off g g' a (axialEvents a b hd))
    (hside : ∀ b bh,targets[k]?=some (b,bh)→
      R b ∧ g'.sweep p' port' h' (k+1)=(g.sweep p port h (k+1)).map (List.map (mapEvent f off)) ∧
      ∀ es,g.sweep p port h (k+1)=some es→eventAgreement R f off g g' a es) :
    carryStepRel R f off (carryEntry g p port h d stack targets k r)
      (carryEntry g' p' port' h' d stack' targets' k u) := by
  unfold carryEntry
  simp only [hs,hs',Option.getD_some,ht]
  cases ht0 : targets[k]? with
  | none => exact hm
  | some z =>
    rcases z with ⟨b,bh⟩
    simp only [Option.map_some]
    change carryStepRel R f off
      (if carryGuard r a ah id then _ else _) (if carryGuard u (f a) (heading off a ah) id then _ else _)
    have hguard := carryGuard_match hf hm ha hah hid hh
    by_cases hg : carryGuard r a ah id
    · simp only [hg,hguard.mpr hg,if_true]; exact hm
    · have hg' : ¬carryGuard u (f a) (heading off a ah) id := fun h=>hg (hguard.mp h)
      simp only [hg,hg',if_false]
      by_cases hd : d=2
      · simp only [hd,if_true]
        obtain ⟨hb,hstep,hev⟩ := hax b bh ht0
        rw [hstep]
        cases hx : step g a ((ah+2)%4) with
        | none => rfl
        | some v =>
          rcases v with ⟨q,dh⟩
          simp only [Option.map_some]
          have he := hev q dh hx
          change carryStepRel R f off (carryComplete g stack k r a b bh id (axialEvents a b dh))
            (carryComplete g' stack' k u (f a) (f b) (heading off b bh) id (axialEvents (f a) (f b) (heading off b dh)))
          rw [← axial_events_map f off a b dh]
          exact carryComplete_commutes hf hm ha hb hlen hscan (fun x hx=>(he x hx).1) (fun x hx=>(he x hx).2)
      · simp only [hd,if_false]
        obtain ⟨hb,hstep,hev⟩ := hside b bh ht0
        rw [hstep]
        cases hx : g.sweep p port h (k+1) with
        | none => rfl
        | some es =>
          simp only [Option.map_some]
          have he := hev es hx
          exact carryComplete_commutes hf hm ha hb hlen hscan (fun x hx=>(he x hx).1) (fun x hx=>(he x hx).2)

end HyperbolicBugma.TransitionFrame
