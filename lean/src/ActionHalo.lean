import ActionExact
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan
set_option maxHeartbeats 1000000

/-- Exactly the chosen action is lifted, with full stationary inventory,
all empty headings, and preserved supported enemy. -/
theorem action_halo_lift {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q nh : Nat} (HG : ActionHalo R g p h a ah d)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (Hnorm : EmptyNormalized s) (hd : d<4)
    (hp : poseStep g p h d=some (q,nh)) :
    ∃ t b bh,transition g s d=.ok (some t) ∧ Carrier g t q nh b bh ∧
      Sentinel g t e eh v vh ∧ t.cells.size=s.cells.size ∧
      (∀ j<s.cells.size,restCell t q b j=restCell s p a j) ∧ EmptyNormalized t := by
  have hpFar:=HB.remote p HG.heroMem
  have haFar:=HB.remote a HG.heartMem
  by_cases hd0 : d=0
  · subst d
    have hq : step g p ((h+0)%4)=some (a,ah) := by simpa [Nat.mod_eq_of_lt C.headingBound] using C.stepAhead
    rw [poseStep_known C.stepAhead hq] at hp
    rw [show (ah+4-0)%4=ah by have := C.attachedHeadingBound;omega] at hp
    cases hb : step g a ah with
    | none=>simp [hb] at hp
    | some z=>
      rcases z with ⟨b,bh⟩
      simp only [hb,show decide (0%2=1)=false by decide,Bool.false_and,if_false,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩:=hp
      have H:=action_forward_exact HG HB G C Hnorm hb
      obtain ⟨ht,HU,hNU⟩:=H
      obtain ⟨q',nh',b',bh',C',hr⟩:=HU.pose
      have eqQ : q'=a := C'.player.symm.trans (movedHero_player _ _ _ _)
      subst q'
      have hha : (movedHero (movedHeart s a b bh) p a ah).cells[a]! =⟨1,ah⟩ :=
        movedHero_cell (by rw [movedHeart_size];exact C.aBound)
      have eqH : nh'=ah := congrArg Entity.h (C'.hero.symm.trans hha)
      subst nh'
      exact ⟨_,_,_,ht,C',HU.sentinel,HU.size,hr,hNU⟩
  · cases hq : step g p ((h+d)%4) with
    | none=>rw [poseStep_missing hq] at hp;contradiction
    | some u=>
      rcases u with ⟨r,td⟩
      have Q:=action_other_ready HG HB hd0 hq
      rw [poseStep_known C.stepAhead hq] at hp
      cases hb : step g r ((td+4-d)%4) with
      | none=>simp [hb] at hp
      | some z=>
        rcases z with ⟨b,bh⟩
        have B:=Q.target b bh hb
        rw [hb] at hp
        change (if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a r) then none else some (r,(td+4-d)%4))=some (q,nh) at hp
        have hgood : (decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a r))=false := by
          cases hc : decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a r) with
          | false=>rfl
          | true=>simp only [hc,beq_self_eq_true,if_true] at hp;contradiction
        have hEq : q=r ∧ nh=(td+4-d)%4 := by
          simp only [hgood,Bool.false_eq_true,if_false] at hp
          exact Prod.mk.inj (Option.some.inj hp).symm
        obtain ⟨hqE,hnhE⟩:=hEq
        subst q
        subst nh
        let out:=movedHeart (movedHero s p r ((td+4-d)%4)) a b bh
        have Hupd : transition g s d=.ok (some out) ∧ LiveUpdate g s out p h a ah e eh v vh ∧ EmptyNormalized out := by
          by_cases hd2 : d=2
          · subst d
            exact action_reverse_exact HG HB G C Hnorm hq hb
          · have hOdd : d%2=1 := by omega
            have hOddB : decide (d%2=1)=true := by simp [hOdd]
            rw [hOddB,Bool.true_and] at hgood
            exact action_lateral_exact HG HB G C Hnorm hd hd0 hd2 hq hb hgood
        obtain ⟨ht,HU,hNU⟩:=Hupd
        obtain ⟨q',h',b',bh',C',hr⟩:=HU.pose
        have hpl : out.player=r := by rw [movedHeart_player,movedHero_player]
        have eqQ : q'=r := C'.player.symm.trans hpl
        subst q'
        have hout : out.cells[r]! =⟨1,(td+4-d)%4⟩ := by
          unfold out
          rw [movedHeart_outside (by rw [movedHero_size];exact Q.bound) (Ne.symm Q.distinct) B.distinct,movedHero_cell Q.bound]
        have eqH : h'=(td+4-d)%4 := congrArg Entity.h (C'.hero.symm.trans hout)
        subst h'
        exact ⟨_,_,_,ht,C',HU.sentinel,HU.size,hr,hNU⟩
end HyperbolicBugma.HaloTransport
