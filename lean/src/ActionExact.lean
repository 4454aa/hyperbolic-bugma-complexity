import ActionHaloCore
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan

theorem action_forward_exact {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh b bh : Nat} (HG : ActionHalo R g p h a ah 0)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (Hnorm : EmptyNormalized s)
    (hb : step g a ah=some (b,bh)) :
    let t:=movedHero (movedHeart s a b bh) p a ah
    transition g s 0=.ok (some t) ∧ LiveUpdate g s t p h a ah e eh v vh ∧ EmptyNormalized t := by
  have B:=action_forward_ready HG HB hb
  exact ⟨forward_live C G hb B.blank B.heading (HB.remote p HG.heroMem) (HB.remote a HG.heartMem) B.far B.scan,
    action_forward_update C G HG HB hb,normalized_movedHero (normalized_movedHeart Hnorm)⟩

theorem action_reverse_exact {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh q td b bh : Nat} (HG : ActionHalo R g p h a ah 2)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (Hnorm : EmptyNormalized s)
    (hq : step g p ((h+2)%4)=some (q,td)) (hb : step g q ((td+4-2)%4)=some (b,bh)) :
    let t:=movedHeart (movedHero s p q ((td+4-2)%4)) a b bh
    transition g s 2=.ok (some t) ∧ LiveUpdate g s t p h a ah e eh v vh ∧ EmptyNormalized t := by
  have Q:=action_other_ready HG HB (by decide : 2≠0) hq
  have B:=Q.target b bh hb
  obtain ⟨z,dh,hz⟩:=Q.reverse rfl
  obtain ⟨rest,hr⟩:=ray_head_of_step G.sizePos hb
  have hr0 : (ray g q ((td+4-2)%4))[0]?=some (b,bh) := by rw [hr];rfl
  exact ⟨reverse_live C G hq Q.blank Q.distinct B.distinct Q.bound hr0 hz B.blank
      (HB.remote p HG.heroMem) Q.far (HB.remote a HG.heartMem) B.far B.scan,
    action_side_update C G HG HB (by decide) (by decide) hq hb,normalized_movedHeart (normalized_movedHero Hnorm)⟩

theorem action_lateral_exact {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q td b bh : Nat} (HG : ActionHalo R g p h a ah d)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (Hnorm : EmptyNormalized s) (hd : d<4) (hd0 : d≠0) (hd2 : d≠2)
    (hq : step g p ((h+d)%4)=some (q,td)) (hb : step g q ((td+4-d)%4)=some (b,bh))
    (hs : (eventsAt g.rows p ((h+d)%4) h).any (blocked a q)=false) :
    let t:=movedHeart (movedHero s p q ((td+4-d)%4)) a b bh
    transition g s d=.ok (some t) ∧ LiveUpdate g s t p h a ah e eh v vh ∧ EmptyNormalized t := by
  have Q:=action_other_ready HG HB hd0 hq
  have B:=Q.target b bh hb
  have S:=Q.side hd2
  let es:=eventsAt g.rows p ((h+d)%4) h
  let U:=movedHero s p q ((td+4-d)%4)
  have hn : ∀ ev∈es,noOtherHeart U a ev := fun ev hm=>side_noOtherHeart S Q.bound hm
  refine ⟨?_,action_side_update C G HG HB hd hd0 hq hb,normalized_movedHeart (normalized_movedHero Hnorm)⟩
  dsimp only
  rw [lateral_stable_live_or_dead C G hd hd0 hd2 hq Q.blank Q.distinct B.distinct Q.bound hb
    es S.1 hn B.blank (HB.remote p HG.heroMem) Q.far (HB.remote a HG.heartMem) B.far B.scan]
  change (if es.all (safeEvent U a) then _ else _) = _
  rw [all_safe_eq S]
  change (if !es.any (blocked a q) then _ else _) = _
  rw [hs]
  rfl
end HyperbolicBugma.HaloTransport
