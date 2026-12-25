import HaloTransport

namespace HyperbolicBugma.SafeTransportNoWin
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierSettlement HyperbolicBugma.LateralSettlement
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.RoomTransport HyperbolicBugma.HaloTransport
open HyperbolicBugma.EmptySweepExact

/-- Unlike the live-pose projection alone, this theorem distinguishes
death from winning: no actual successful action in a certified empty
transport halo can destroy the remote actual goal. -/
theorem transport_ready_noWin {g : Geometry} {s t : State}
    {p h a ah e eh v vh d : Nat}
    (R : TransportReady g s p h a ah e eh v vh)
    (hd:d<4) (ht:transition g s d=.ok (some t)) : t.status≠1 := by
  have C:=R.carrier
  by_cases hd0:d=0
  · subst d
    cases hb:step g a ah with
    | none=>
      rw [transition_raw,raw_forward_blocked C hb] at ht
      simp [Except.map,Option.map] at ht
    | some z=>
      rcases z with ⟨b,bh⟩
      have B:=R.forward b bh hb
      rw [forward_live C R.sentinel hb B.blank B.heading R.heroFar R.heartFar B.far B.scan] at ht
      simp only [Except.ok.injEq,Option.some.injEq] at ht
      subst t
      rw [movedHero_status,movedHeart_status,C.status]
      decide
  · cases hq:step g p ((h+d)%4) with
    | none=>rw [raw_blocked_stable C hd hq] at ht;simp at ht
    | some z=>
      rcases z with ⟨q,td⟩
      have Q:=R.other d hd hd0 q td hq
      cases hb:step g q ((td+4-d)%4) with
      | none=>
        rw [no_target_dead C R.sentinel hd hd0 hq Q.blank Q.bound hb R.heroFar Q.far] at ht
        simp only [Except.ok.injEq,Option.some.injEq] at ht
        subst t
        simp
      | some z=>
        rcases z with ⟨b,bh⟩
        have B:=Q.target b bh hb
        by_cases hd2:d=2
        · subst d
          obtain ⟨z,dh,hz⟩:=Q.reverse rfl
          obtain ⟨rest,hr⟩:=ray_head_of_step R.sentinel.sizePos hb
          have hr0 : (ray g q ((td+4-2)%4))[0]?=some (b,bh) := by rw [hr];rfl
          rw [reverse_live C R.sentinel hq Q.blank Q.distinct B.distinct Q.bound hr0 hz B.blank
            R.heroFar Q.far R.heartFar B.far B.scan] at ht
          simp only [Except.ok.injEq,Option.some.injEq] at ht
          subst t
          rw [movedHeart_status,movedHero_status,C.status]
          simp
        · have S:=Q.side hd2
          let es:=eventsAt g.rows p ((h+d)%4) h
          let U:=movedHero s p q ((td+4-d)%4)
          have hn : ∀ ev∈es,noOtherHeart U a ev := fun ev hm=>side_noOtherHeart S Q.bound hm
          rw [lateral_stable_live_or_dead C R.sentinel hd hd0 hd2 hq Q.blank Q.distinct B.distinct Q.bound hb
            es S.1 hn B.blank R.heroFar Q.far R.heartFar B.far B.scan] at ht
          change (if es.all (safeEvent U a) then (Except.ok (some (movedHeart U a b bh)) : Except String (Option State))
             else Except.ok (some {clear U q with status:=2})) = Except.ok (some t) at ht
          split at ht
          · simp only [Except.ok.injEq,Option.some.injEq] at ht
            subst t
            rw [movedHeart_status,movedHero_status,C.status]
            simp
          · simp only [Except.ok.injEq,Option.some.injEq] at ht
            subst t
            simp

theorem halo_transport_noWin {R : Nat→Prop} {g : Geometry} {s t : State}
    {p h a ah e eh v vh d : Nat}
    (HG : HaloGeometry R g p h a ah) (HB : HaloBoard R s p a e v)
    (G : Sentinel g s e eh v vh) (C : Carrier g s p h a ah)
    (hd:d<4) (ht:transition g s d=.ok (some t)) : t.status≠1 :=
  transport_ready_noWin (halo_ready HG HB G C.player C.status C.hero C.attach) hd ht

end HyperbolicBugma.SafeTransportNoWin
