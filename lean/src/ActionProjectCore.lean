import ActionHaloCore
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan
set_option maxHeartbeats 1000000

/-- A failed relaxed move on a direction-specific clean halo cannot be
useful in the actual game: it is blocked or the hero dies. This stronger
statement rules out accidental terminal victories as well as live moves. -/
theorem action_halo_none_notUseful {R : Nat→Prop} {g : Geometry} {s t : State}
    {p h a ah e eh v vh d : Nat} (HG : ActionHalo R g p h a ah d)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (hd : d<4) (hp : poseStep g p h d=none)
    (ht : transition g s d=.ok (some t)) : t.status≠0 ∧ t.status≠1 := by
  have hpFar:=HB.remote p HG.heroMem
  have haFar:=HB.remote a HG.heartMem
  by_cases hd0 : d=0
  · subst d
    have hq : step g p ((h+0)%4)=some (a,ah) := by simpa [Nat.mod_eq_of_lt C.headingBound] using C.stepAhead
    rw [poseStep_known C.stepAhead hq] at hp
    rw [show (ah+4-0)%4=ah by have := C.attachedHeadingBound;omega] at hp
    cases hb : step g a ah with
    | none=>rw [transition_raw,raw_forward_blocked C hb] at ht;simp [Except.map,Option.map] at ht
    | some z=>simp [hb] at hp
  · cases hq : step g p ((h+d)%4) with
    | none=>rw [raw_blocked_stable C hd hq] at ht;simp at ht
    | some u=>
      obtain ⟨q,td⟩:=u
      have Q:=action_other_ready HG HB hd0 hq
      rw [poseStep_known C.stepAhead hq] at hp
      cases hb : step g q ((td+4-d)%4) with
      | none=>
        rw [no_target_dead C G hd hd0 hq Q.blank Q.bound hb hpFar Q.far] at ht
        simp only [Except.ok.injEq,Option.some.injEq] at ht
        subst t
        change (2:Nat)≠0 ∧ (2:Nat)≠1
        decide
      | some z=>
        obtain ⟨b,bh⟩:=z
        have B:=Q.target b bh hb
        rw [hb] at hp
        change (if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a q)
          then none else some (q,((td+4-d)%4)))=none at hp
        have hbad : (decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a q))=true := by
          cases H : decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a q) with
          | true=>rfl
          | false=>simp [H] at hp
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hbad
        have hd2 : d≠2:=by omega
        have S:=Q.side hd2
        let es:=eventsAt g.rows p ((h+d)%4) h
        let U:=movedHero s p q ((td+4-d)%4)
        have hn : ∀ ev∈es,noOtherHeart U a ev:=fun ev hm=>side_noOtherHeart S Q.bound hm
        rw [lateral_stable_live_or_dead C G hd hd0 hd2 hq Q.blank Q.distinct B.distinct Q.bound hb
          es S.1 hn B.blank hpFar Q.far haFar B.far B.scan] at ht
        have Hsafe : es.all (safeEvent U a)=false := by
          rw [all_safe_eq S]
          rw [hbad.2]
          rfl
        change es.all (safeEvent (movedHero s p q ((td+4-d)%4)) a)=false at Hsafe
        dsimp only at ht
        rw [Hsafe] at ht
        simp only [Bool.false_eq_true,if_false,Except.ok.injEq,Option.some.injEq] at ht
        subst t
        change (2:Nat)≠0 ∧ (2:Nat)≠1
        decide
end HyperbolicBugma.HaloTransport
