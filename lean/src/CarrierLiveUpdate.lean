import CarrierRest
import GuardedScanSound

namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan

structure LiveUpdate (g : Geometry) (s t : State) (p h a ah e eh v vh : Nat) : Prop where
  pose : ∃ q nh b bh,Carrier g t q nh b bh ∧
      (∀ j<s.cells.size,restCell t q b j=restCell s p a j)
  sentinel : Sentinel g t e eh v vh
  size : t.cells.size=s.cells.size

theorem forward_update {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh b bh : Nat} (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh) (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (hb : step g a ah=some (b,bh)) :
    LiveUpdate g s (movedHero (movedHeart s a b bh) p a ah) p h a ah e eh v vh := by
  obtain ⟨hbR,hbp,hba,hbh,hstop⟩:=HG.forward b bh hb
  have hbB:=HB.bound b hbR
  have hsz : (movedHero (movedHeart s a b bh) p a ah).cells.size=s.cells.size := by
    rw [movedHero_size,movedHeart_size]
  have hscan:=forward_halo_scan HB HG.positive HG.heroMem HG.heartMem hbR HG.distinct hbp hba hb hstop
  have hC : Carrier g (movedHero (movedHeart s a b bh) p a ah) a ah b bh := by
    refine ⟨movedHero_player _ _ _ _,?_,by rw [hsz];exact C.aBound,by rwa [hsz],Ne.symm hba,?_,?_,
      C.attachedHeadingBound,hbh,hb,hscan⟩
    · rw [movedHero_status,movedHeart_status,C.status]
    · exact movedHero_cell (by rw [movedHeart_size]; exact C.aBound)
    · rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm hbp) (Ne.symm hba)]
      exact movedHeart_cell hbB (Ne.symm hba)
  exact ⟨⟨a,ah,b,bh,hC,fun j hj=>forward_rest C.pBound hj C.distinct hbp hba
      (HB.empty b hbR hbp hba)⟩,
    sentinel_moved_hero (sentinel_moved_heart G (HB.remote a HG.heartMem) (HB.remote b hbR))
      (HB.remote p HG.heroMem) (HB.remote a HG.heartMem),hsz⟩

theorem side_update {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q td b bh : Nat} (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh) (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (hd : d<4) (hd0 : d≠0)
    (hq : step g p ((h+d)%4)=some (q,td))
    (hb : step g q ((td+4-d)%4)=some (b,bh)) :
    LiveUpdate g s (movedHeart (movedHero s p q ((td+4-d)%4)) a b bh) p h a ah e eh v vh := by
  obtain ⟨hqR,hqp,hqa,hT,_,_⟩:=HG.other d hd hd0 q td hq
  obtain ⟨hbR,hbq,hba,hstop⟩:=hT b bh hb
  have hqB:=HB.bound q hqR
  have hbB:=HB.bound b hbR
  let nh:=(td+4-d)%4
  let u:=movedHeart (movedHero s p q nh) a b bh
  have hsz : u.cells.size=s.cells.size := by rw [movedHeart_size,movedHero_size]
  have hscan:=lateral_halo_scan HB HG.positive HG.heroMem HG.heartMem hqR hbR hqp hqa hbq hba hb hstop
  have hC : Carrier g u q nh b bh := by
    refine ⟨?_,?_,by rwa [hsz],by rwa [hsz],Ne.symm hbq,?_,?_,
      by unfold nh;omega,step_heading_lt hb,hb,hscan⟩
    · rw [movedHeart_player,movedHero_player]
    · rw [movedHeart_status,movedHero_status,C.status]
    · rw [movedHeart_outside (by rwa [movedHero_size]) (Ne.symm hqa) hbq]
      exact movedHero_cell hqB
    · exact movedHeart_cell (by rwa [movedHero_size]) (Ne.symm hba)
  exact ⟨⟨q,nh,b,bh,hC,fun j hj=>side_rest C.pBound C.aBound hj C.distinct hqp hqa hbq hba
      (HB.empty q hqR hqp hqa) (fun hp=>HB.empty b hbR hp hba)⟩,
    sentinel_moved_heart (sentinel_moved_hero G (HB.remote p HG.heroMem) (HB.remote q hqR))
      (HB.remote a HG.heartMem) (HB.remote b hbR),hsz⟩

/-- Every live outcome of an exact empty-halo transport updates only the
two carrier cells, preserves their one-heart semantics, and preserves
the entire stationary inventory and actual terminal sentinel. -/
theorem halo_live_update {R : Nat→Prop} {g : Geometry} {s t : State}
    {p h a ah e eh v vh d : Nat} (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (hd : d<4)
    (ht : transition g s d=.ok (some t)) (hl : t.status=0) :
    LiveUpdate g s t p h a ah e eh v vh := by
  let Rdy:=halo_ready HG HB G C.player C.status C.hero C.attach
  by_cases hd0 : d=0
  · subst d
    cases hb : step g a ah with
    | none=>rw [transition_raw,raw_forward_blocked C hb] at ht;simp [Except.map,Option.map] at ht
    | some z=>
      rcases z with ⟨b,bh⟩
      have B:=Rdy.forward b bh hb
      have hh:=forward_live C G hb B.blank B.heading Rdy.heroFar Rdy.heartFar B.far B.scan
      rw [hh] at ht
      simp only [Except.ok.injEq,Option.some.injEq] at ht
      subst t
      exact forward_update C G HG HB hb
  · cases hq : step g p ((h+d)%4) with
    | none=>rw [raw_blocked_stable C hd hq] at ht;simp at ht
    | some z=>
      rcases z with ⟨q,td⟩
      have Q:=Rdy.other d hd hd0 q td hq
      cases hb : step g q ((td+4-d)%4) with
      | none=>
        rw [no_target_dead C G hd hd0 hq Q.blank Q.bound hb Rdy.heroFar Q.far] at ht
        simp only [Except.ok.injEq,Option.some.injEq] at ht
        subst t
        contradiction
      | some z=>
        rcases z with ⟨b,bh⟩
        have B:=Q.target b bh hb
        by_cases hd2 : d=2
        · subst d
          obtain ⟨z,dh,hz⟩:=Q.reverse rfl
          obtain ⟨rest,hr⟩:=ray_head_of_step G.sizePos hb
          have hr0 : (ray g q ((td+4-2)%4))[0]?=some (b,bh) := by rw [hr];rfl
          rw [reverse_live C G hq Q.blank Q.distinct B.distinct Q.bound hr0 hz B.blank
            Rdy.heroFar Q.far Rdy.heartFar B.far B.scan] at ht
          simp only [Except.ok.injEq,Option.some.injEq] at ht
          subst t
          exact side_update C G HG HB hd hd0 hq hb
        · have S:=Q.side hd2
          let es:=eventsAt g.rows p ((h+d)%4) h
          let U:=movedHero s p q ((td+4-d)%4)
          have hn : ∀ ev∈es,noOtherHeart U a ev := fun ev hm=>side_noOtherHeart S Q.bound hm
          rw [lateral_stable_live_or_dead C G hd hd0 hd2 hq Q.blank Q.distinct B.distinct Q.bound hb
            es S.1 hn B.blank Rdy.heroFar Q.far Rdy.heartFar B.far B.scan] at ht
          change (if es.all (safeEvent U a) then Except.ok (some (movedHeart U a b bh))
            else Except.ok (some {clear U q with status:=2}))=Except.ok (some t) at ht
          split at ht
          · simp only [Except.ok.injEq,Option.some.injEq] at ht
            subst t
            exact side_update C G HG HB hd hd0 hq hb
          · simp only [Except.ok.injEq,Option.some.injEq] at ht
            subst t
            contradiction

/-- A successful empty pose edge has a real live-state witness; no
phantom successful edge is introduced in a proven empty halo. -/
theorem halo_lift_live {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q nh : Nat} (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (hd : d<4) (hp : poseStep g p h d=some (q,nh)) :
    ∃ t,transition g s d=.ok (some t) ∧
      ∃ b bh,Carrier g t q nh b bh ∧ Sentinel g t e eh v vh ∧ t.cells.size=s.cells.size ∧
        (∀ j<s.cells.size,restCell t q b j=restCell s p a j) := by
  have h:=halo_transport_exact HG HB G C.player C.status C.hero C.attach hd
  rw [hp] at h
  cases ht : transition g s d with
  | error msg=>rw [ht] at h;simp [livePose] at h
  | ok z=>
    cases z with
    | none=>rw [ht] at h;simp [livePose] at h
    | some t=>
      rw [ht] at h
      by_cases hstat : t.status=0
      · have hpq : t.player=q ∧ t.cells[t.player]!.h=nh := by simpa [livePose,hstat] using h
        have H:=halo_live_update HG HB G C hd ht hstat
        obtain ⟨q',nh',b,bh,C',hrest⟩:=H.pose
        have hq : q'=q := C'.player.symm.trans hpq.1
        have hh : nh'=nh := by rw [C'.player,C'.hero] at hpq;exact hpq.2
        subst q';subst nh'
        exact ⟨t,rfl,b,bh,C',H.sentinel,H.size,hrest⟩
      · simp [livePose,hstat] at h

end HyperbolicBugma.HaloTransport
