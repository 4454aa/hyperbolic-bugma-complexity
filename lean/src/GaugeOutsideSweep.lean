import GaugeGroup
import OutsideSweep
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep

def imageRegion (R : Nat→Bool) (f : Nat→Nat) (q : Nat) : Prop := ∃ p,R p=true ∧ f p=q
theorem image_mem {R : Nat→Bool} {f : Nat→Nat} {p : Nat} (hp : R p=true) : imageRegion R f (f p) := ⟨p,hp,rfl⟩

theorem mapped_movesIn {R : Nat→Bool} {f off : Nat→Nat} {ms : List (Nat×Nat×Nat)}
    (hm : movesIn (fun q=>R q=true) ms) : movesIn (imageRegion R f) (relabel f off ms) := by
  intro z hz
  unfold relabel at hz
  obtain ⟨m,hm',he⟩:=List.mem_map.mp hz
  rcases m with ⟨a,b,h⟩
  subst z
  exact ⟨image_mem (hm _ hm').1,image_mem (hm _ hm').2⟩

theorem mapped_plansIn {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat} {s t : State}
    {p : Nat} {e : Event}
    (ha : localPlanAgreement g g' s t f off p e)
    (hm : plansIn (fun q=>R q=true) g s p e) :
    plansIn (imageRegion R f) g' t (f p) (mapEvent f off e) := by
  intro q d ms hq hd hp
  cases he : e.cell with
  | none=>simp [mapEvent,he] at hq
  | some a=>
    cases hd0 : e.port with
    | none=>simp [mapEvent,he,hd0] at hd
    | some b=>
      simp only [mapEvent,he,hd0,Option.map_some,Option.some.injEq] at hq hd
      change some (f a)=some q at hq
      change some (heading off a b)=some d at hd
      injection hq with hq
      injection hd with hd
      subst q
      subst d
      rw [ha.2 a b he hd0] at hp
      cases hx : pushPlan g s a b (some p) with
      | none=>simp [hx] at hp
      | some xs=>
        simp only [hx] at hp
        change some (relabel f off xs)=some ms at hp
        injection hp with hp
        subst ms
        exact mapped_movesIn (hm a b xs he hd0 hx)

theorem sweepSafe_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    (hf : ∀ x y,f x=f y→x=y) (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hs : g.rows.size≤g'.rows.size) {a : Nat} {gs : List (List Event)}
    {r u : SweepAcc} (hm : sweepAccRel (fun q=>R q=true) f off r u)
    (hc : groupsReadD D R g a gs r=true) :
    SweepSafe (imageRegion R f) g' (f a) (relabelGroup f off gs) u := by
  induction gs generalizing r u with
  | nil=>trivial
  | cons group gs ih=>
    simp only [groupsReadD,Bool.and_eq_true] at hc
    have h := fun e he=>event_checkedOff hf hm.2.2.2.2.1 hstep hs (List.all_eq_true.mp hc.1 e he)
    have hgroup:=group_commutes hm.2.2.2.2.1 hf (fun e he=>(h e he).1) (fun e he=>(h e he).2)
    have hst:=sweepEntry_commutes hf hm (events_checkedD hc.1) hgroup
    simp only [relabelGroup,List.map_cons,SweepSafe]
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
      exact mapped_plansIn (h e' he').1 (h e' he').2
    · cases he : sweepEntry g a group r with
      | done v=>
        cases hh : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
        | done u'=>trivial
        | yield u'=>simp [he,hh,sweepStepRel] at hst
      | yield v=>
        cases hh : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
        | done u'=>trivial
        | yield u'=>exact ih (by simpa [he,hh,sweepStepRel] using hst) (by simpa [he] using hc.2)

theorem sweepOutside_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {a b : Nat} {s t u : State} {es : List Event} {ms : List Nat}
    (hf : ∀ x y,f x=f y→x=y) (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hs : g.rows.size≤g'.rows.size) (hm : related (fun q=>R q=true) f off s t)
    (hc : groupsReadD D R g a (eventGroups es) ⟨none,[],[],s⟩=true)
    (he : sweepApply g' t (f a) (f b) (es.map (mapEvent f off))=some (u,ms)) :
    StableOutside (imageRegion R f) t u := by
  apply sweep_preserves ?_ he
  rw [eventGroups_commutes]
  have hinit : sweepAccRel (fun q=>R q=true) f off (initialAcc s) (initialAcc t) :=
    ⟨Or.inl rfl,rfl,rfl,rfl,hm,by simp [initialAcc,eventsIn]⟩
  exact sweepSafe_checkedOff hf hstep hs hinit hc
end HyperbolicBugma.ReadAudit
