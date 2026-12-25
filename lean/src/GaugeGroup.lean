import DirectionalReadAudit
import GaugePush
import DirectionalGroup
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame

theorem event_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hs : g.rows.size≤g'.rows.size) {a : Nat} {ev : Event}
    (hc : eventReadD D R g s a ev=true) :
    localPlanAgreement g g' s t f off a ev ∧
    plansIn (fun q=>R q=true) g s a ev := by
  cases he : ev.cell with
  | none =>
    exact ⟨⟨fun q h=>by rw [he] at h; contradiction,
      fun q d h=>by rw [he] at h; contradiction⟩,
      fun q d ms h=>by rw [he] at h; contradiction⟩
  | some q=>
    simp only [eventReadD,he,Bool.and_eq_true] at hc
    have hq:=hc.1.1
    have hx:=related_id hm hq
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro r hr
      rw [he] at hr
      simp only [Option.some.injEq] at hr
      subst r
      exact hx
    · intro r d hr hd
      rw [he] at hr
      simp only [Option.some.injEq] at hr
      subst r
      have hp : pushReadD D R g s (some a) (g.rows.size+1) q d=true := by simpa [hd] using hc.2
      exact push_checkedOff hf hm hstep hp hs
    · intro r d ms hr hd hp
      rw [he] at hr
      simp only [Option.some.injEq] at hr
      subst r
      have hh : pushReadD D R g s (some a) (g.rows.size+1) q d=true := by simpa [hd] using hc.2
      exact push_plan_support (pushReadD_old hh) hp

theorem sweepLoop_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    (hf : ∀ x y,f x=f y→x=y) (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hs : g.rows.size≤g'.rows.size) {a : Nat} {gs : List (List Event)}
    {r u : SweepAcc} (hm : sweepAccRel (fun q=>R q=true) f off r u)
    (hc : groupsReadD D R g a gs r=true) :
    sweepAccRel (fun q=>R q=true) f off (sweepLoop g a gs r)
      (sweepLoop g' (f a) (relabelGroup f off gs) u) := by
  induction gs generalizing r u with
  | nil=>exact hm
  | cons group gs ih=>
    simp only [groupsReadD,Bool.and_eq_true] at hc
    have h := fun e he=>event_checkedOff hf hm.2.2.2.2.1 hstep hs (List.all_eq_true.mp hc.1 e he)
    have hgroup := group_commutes hm.2.2.2.2.1 hf (fun e he=>(h e he).1) (fun e he=>(h e he).2)
    have hst := sweepEntry_commutes hf hm (events_checkedD hc.1) hgroup
    simp only [relabelGroup,List.map_cons,sweepLoop]
    cases he : sweepEntry g a group r with
    | done v=>
      cases hh : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
      | done u'=>simpa [he,hh,sweepStepRel] using hst
      | yield u'=>simp [he,hh,sweepStepRel] at hst
    | yield v=>
      cases hh : sweepEntry g' (f a) (group.map (mapEvent f off)) u with
      | done u'=>simp [he,hh,sweepStepRel] at hst
      | yield u'=>
        exact ih (by simpa [he,hh,sweepStepRel] using hst) (by simpa [he] using hc.2)

theorem sweep_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {a b : Nat} {s t : State} {es : List Event}
    (hf : ∀ x y,f x=f y→x=y) (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hs : g.rows.size≤g'.rows.size)
    (hm : related (fun q=>R q=true) f off s t) (hb : R b=true)
    (hc : groupsReadD D R g a (eventGroups es) ⟨none,[],[],s⟩=true) :
    groupRelated (fun q=>R q=true) f off (sweepApply g s a b es)
      (sweepApply g' t (f a) (f b) (es.map (mapEvent f off))) := by
  rw [sweepApply_planned,sweepApply_planned]
  unfold sweepPlanned
  rw [eventGroups_commutes]
  let r : SweepAcc:=⟨none,[],[],s⟩
  let u : SweepAcc:=⟨none,[],[],t⟩
  have hinit : sweepAccRel (fun q=>R q=true) f off r u :=
    ⟨Or.inl rfl,rfl,rfl,rfl,hm,by simp [r,eventsIn]⟩
  have hloop:=sweepLoop_checkedOff hf hstep hs hinit hc
  generalize hr : sweepLoop g a (eventGroups es) r = r' at hloop
  generalize hu : sweepLoop g' (f a) (relabelGroup f off (eventGroups es)) u = u' at hloop
  dsimp only
  rcases hloop with ⟨htag,htag',_,hmov,hrel,_⟩
  rcases htag with h|h
  · have hid : u'.snd.snd.snd.cells[f b]!.id=r'.snd.snd.snd.cells[b]!.id := by
      simp [(hrel.1 b hb).2.2,mapEntity]
    simp only [htag',h,hid]
    split
    · trivial
    · exact ⟨hrel,hmov⟩
  · simp [htag',h,groupRelated]

end HyperbolicBugma.ReadAudit
