import CarrierNormalization
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan
set_option maxHeartbeats 1000000

/-- Direction-specific halo: unchosen moves need not avoid the enemy or
stock. Only the cells actually read by this particular action are protected. -/
structure ActionHalo (R : Nat→Prop) (g : Geometry) (p h a ah d : Nat) : Prop where
  positive : 0<g.rows.size
  heroMem : R p
  heartMem : R a
  distinct : p≠a
  forward : d=0→∀ b bh,step g a ah=some (b,bh) →
    R b ∧ b≠p ∧ b≠a ∧ bh<4 ∧ (∀ j jh,step g b bh=some (j,jh)→R j ∧ j≠a ∧ j≠b)
  other : d≠0 → ∀ q td,step g p ((h+d)%4)=some (q,td) →
    R q ∧ q≠p ∧ q≠a ∧
      (∀ b bh,step g q ((td+4-d)%4)=some (b,bh)→
        R b ∧ b≠q ∧ b≠a ∧ (∀ j jh,step g b bh=some (j,jh)→R j ∧ j≠q ∧ j≠b)) ∧
      (d=2→∃ z dh,step g a ((ah+2)%4)=some (z,dh)) ∧
      (d≠2→g.sweep p ((h+d)%4) h 1=some (eventsAt g.rows p ((h+d)%4) h) ∧
        ∀ ev∈eventsAt g.rows p ((h+d)%4) h,∀ j,ev.cell=some j→ R j)

theorem action_halo_from_full {R : Nat→Prop} {g : Geometry} {p h a ah d : Nat}
    (H : HaloGeometry R g p h a ah) (hd : d<4) : ActionHalo R g p h a ah d :=
  ⟨H.positive,H.heroMem,H.heartMem,H.distinct,fun _=>H.forward,H.other d hd⟩

theorem action_forward_update {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh b bh : Nat} (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh) (HG : ActionHalo R g p h a ah 0)
    (HB : HaloBoard R s p a e v) (hb : step g a ah=some (b,bh)) :
    LiveUpdate g s (movedHero (movedHeart s a b bh) p a ah) p h a ah e eh v vh := by
  obtain ⟨hbR,hbp,hba,hbh,hstop⟩:=HG.forward rfl b bh hb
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

theorem action_side_update {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q td b bh : Nat} (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh) (HG : ActionHalo R g p h a ah d)
    (HB : HaloBoard R s p a e v) (hd : d<4) (hd0 : d≠0)
    (hq : step g p ((h+d)%4)=some (q,td))
    (hb : step g q ((td+4-d)%4)=some (b,bh)) :
    LiveUpdate g s (movedHeart (movedHero s p q ((td+4-d)%4)) a b bh) p h a ah e eh v vh := by
  obtain ⟨hqR,hqp,hqa,hT,_,_⟩:=HG.other hd0 q td hq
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


theorem action_forward_ready {R : Nat→Prop} {g : Geometry} {s : State} {p h a ah e v b bh : Nat}
    (HG : ActionHalo R g p h a ah 0) (HB : HaloBoard R s p a e v)
    (he : step g a ah=some (b,bh)) : ForwardReady g s p a ah b bh e v := by
  obtain ⟨hm,hbp,hba,hbh,hstop⟩:=HG.forward rfl b bh he
  exact ⟨HB.empty b hm hbp hba,hbh,HB.remote b hm,
      forward_halo_scan HB HG.positive HG.heroMem HG.heartMem hm HG.distinct hbp hba he hstop⟩

theorem action_other_ready {R : Nat→Prop} {g : Geometry} {s : State} {p h a ah d e v q td : Nat}
    (HG : ActionHalo R g p h a ah d) (HB : HaloBoard R s p a e v)
    (hd0 : d≠0) (he : step g p ((h+d)%4)=some (q,td)) : OtherReady g s p h a ah d q td e v := by
  obtain ⟨hq,hqp,hqa,hT,hR,hSide⟩:=HG.other hd0 q td he
  refine ⟨HB.empty q hq hqp hqa,hqa,HB.bound q hq,HB.remote q hq,?_,hR,?_⟩
  · intro b bh ht
    obtain ⟨hm,hbq,hba,hstop⟩:=hT b bh ht
    exact ⟨hbq,HB.remote b hm,hero_moved_halo_empty HB HG.heroMem hm hqp hba hbq,
      lateral_halo_scan HB HG.positive HG.heroMem HG.heartMem hq hm hqp hqa hbq hba ht hstop⟩
  · intro hd2
    obtain ⟨hgeom,hevs⟩:=hSide hd2
    refine ⟨hgeom,?_⟩
    intro ev hev j hj hja
    have hR:=hevs ev hev j hj
    constructor
    · intro hz hEq
      subst j
      rw [movedHero_cell (HB.bound q hq)] at hz
      contradiction
    · exact hero_moved_halo_empty HB HG.heroMem hR hqp hja

end HyperbolicBugma.HaloTransport
