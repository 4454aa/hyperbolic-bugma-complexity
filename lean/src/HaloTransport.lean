import CarrierProjection
set_option maxHeartbeats 3000000
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame HyperbolicBugma.RoomTransport

theorem scan103_local {g : Geometry} {s : State} {p h a ah : Nat}
    (hf : 0<g.rows.size) (hp : s.cells[p]! =⟨1,h⟩)
    (ha : s.cells[a]! =⟨103,ah⟩) (hs : step g p h=some (a,ah))
    (hstop : ∀ b bh,step g a ah=some (b,bh) → s.cells[b]!.id=0) :
    scan g s p=[(a,ah,103)] := by
  cases hn : g.rows.size with
  | zero=>omega
  | succ n=>
    simp only [scan,hp,ray,hn,rayAux,hs]
    cases n with
    | zero=>simp [rayAux,scanAux,ha,heart]
    | succ n=>
      cases ht : step g a ah with
      | none=>simp [rayAux,ht,scanAux,ha,heart]
      | some z=>
        rcases z with ⟨b,bh⟩
        have hb:=hstop b bh ht
        simp [rayAux,ht,scanAux,ha,hb,heart]

theorem clear_cell {s : State} {q : Nat} (hq : q<s.cells.size) :
    (clear s q).cells[q]! =⟨0,0⟩ := by rw [clear,write_read hq];simp

theorem movedHero_old_empty {s : State} {p q nh : Nat} (hp : p<s.cells.size) (hne : q≠p) :
    (movedHero s p q nh).cells[p]!.id=0 := by
  have hp' : p<(clear s p).cells.size := by rwa [clear_size]
  unfold movedHero
  change (write (clear s p) q 1 nh).cells[p]!.id=0
  rw [write_outside hp' hne,clear_cell hp]

theorem movedHeart_old_empty {s : State} {a b bh : Nat} (ha : a<s.cells.size) :
    (movedHeart s a b bh).cells[a]!.id=0 := by
  unfold movedHeart
  have ha' : a<(write s b 103 bh).cells.size := by rwa [write_size]
  rw [clear_cell ha']

structure HaloBoard (R : Nat→Prop) (s : State) (p a e v : Nat) : Prop where
  bound : ∀ j,R j→j<s.cells.size
  remote : ∀ j,R j→j≠e ∧ j≠v
  empty : ∀ j,R j→j≠p→j≠a→s.cells[j]!.id=0

theorem hero_moved_halo_empty {R : Nat→Prop} {s : State} {p a e v q nh j : Nat}
    (H : HaloBoard R s p a e v) (hp : R p) (hj : R j) (hqp : q≠p)
    (ha : j≠a) (hq : j≠q) :
    (movedHero s p q nh).cells[j]!.id=0 := by
  by_cases he : j=p
  · subst j
    exact movedHero_old_empty (H.bound p hp) hqp
  · rw [movedHero_outside (H.bound j hj) (Ne.symm he) (Ne.symm hq)]
    exact H.empty j hj he ha

theorem forward_halo_empty {R : Nat→Prop} {s : State} {p a e v ah b bh j : Nat}
    (H : HaloBoard R s p a e v) (hp : R p) (hj : R j)
    (hpa : p≠a) (hja : j≠a) (hjb : j≠b) :
    (movedHero (movedHeart s a b bh) p a ah).cells[j]!.id=0 := by
  have hjB := H.bound j hj
  have hpB := H.bound p hp
  by_cases he : j=p
  · subst j
    exact movedHero_old_empty (by rwa [movedHeart_size]) (Ne.symm hpa)
  · rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm he) (Ne.symm hja),
      movedHeart_outside hjB (Ne.symm hja) (Ne.symm hjb)]
    exact H.empty j hj he hja

theorem lateral_halo_empty {R : Nat→Prop} {s : State} {p a e v q nh b bh j : Nat}
    (H : HaloBoard R s p a e v) (hp : R p) (ha : R a) (hj : R j)
    (hqp : q≠p) (hjq : j≠q) (hjb : j≠b) :
    (movedHeart (movedHero s p q nh) a b bh).cells[j]!.id=0 := by
  by_cases he : j=a
  · subst j
    exact movedHeart_old_empty (by rw [movedHero_size]; exact H.bound a ha)
  · rw [movedHeart_outside (by have HJ:=H.bound j hj; rwa [movedHero_size]) (Ne.symm he) (Ne.symm hjb)]
    exact hero_moved_halo_empty H hp hj hqp he hjq

theorem forward_halo_scan {R : Nat→Prop} {g : Geometry} {s : State}
    {p a e v ah b bh : Nat}
    (H : HaloBoard R s p a e v) (hf : 0<g.rows.size) (hp : R p) (ha : R a) (hb : R b)
    (hpa : p≠a) (hbp : b≠p) (hba : b≠a)
    (hs : step g a ah=some (b,bh))
    (hstop : ∀ j jh,step g b bh=some (j,jh) → R j ∧ j≠a ∧ j≠b) :
    scan g (movedHero (movedHeart s a b bh) p a ah) a=[(b,bh,103)] := by
  have haB:=H.bound a ha
  have hbB:=H.bound b hb
  have hhero : (movedHero (movedHeart s a b bh) p a ah).cells[a]! = ⟨1,ah⟩ := movedHero_cell (by rw [movedHeart_size]; exact haB)
  refine scan103_local hf hhero ?_ hs ?_
  · rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm hbp) (Ne.symm hba)]
    exact movedHeart_cell hbB (Ne.symm hba)
  · intro j jh ht
    obtain ⟨hj,hja,hjb⟩:=hstop j jh ht
    exact forward_halo_empty H hp hj hpa hja hjb

theorem lateral_halo_scan {R : Nat→Prop} {g : Geometry} {s : State}
    {p a e v q nh b bh : Nat}
    (H : HaloBoard R s p a e v) (hf : 0<g.rows.size) (hp : R p) (ha : R a) (hq : R q) (hb : R b)
    (hqp : q≠p) (hqa : q≠a) (hbq : b≠q) (hba : b≠a)
    (hs : step g q nh=some (b,bh))
    (hstop : ∀ j jh,step g b bh=some (j,jh) → R j ∧ j≠q ∧ j≠b) :
    scan g (movedHeart (movedHero s p q nh) a b bh) q=[(b,bh,103)] := by
  have hqB:=H.bound q hq
  have hbB:=H.bound b hb
  refine scan103_local hf ?_ ?_ hs ?_
  · rw [movedHeart_outside (by rwa [movedHero_size]) (Ne.symm hqa) hbq]
    exact movedHero_cell hqB
  · exact movedHeart_cell (by rwa [movedHero_size]) (Ne.symm hba)
  · intro j jh ht
    obtain ⟨hj,hjq,hjb⟩:=hstop j jh ht
    exact lateral_halo_empty H hp ha hj hqp hjq hjb

/-- Explicit address-level conditions of the consumed radius-three
neighborhood. The set R need not contain the dormant inventory at all:
the original board may have arbitrary hearts outside it. -/
structure HaloGeometry (R : Nat→Prop) (g : Geometry) (p h a ah : Nat) : Prop where
  positive : 0<g.rows.size
  heroMem : R p
  heartMem : R a
  distinct : p≠a
  heading : h<4
  heartHeading : ah<4
  ahead : step g p h=some (a,ah)
  forward : ∀ b bh,step g a ah=some (b,bh) →
    R b ∧ b≠p ∧ b≠a ∧ bh<4 ∧ (∀ j jh,step g b bh=some (j,jh)→R j ∧ j≠a ∧ j≠b)
  other : ∀ d<4,d≠0 → ∀ q td,step g p ((h+d)%4)=some (q,td) →
    R q ∧ q≠p ∧ q≠a ∧
      (∀ b bh,step g q ((td+4-d)%4)=some (b,bh)→
        R b ∧ b≠q ∧ b≠a ∧ (∀ j jh,step g b bh=some (j,jh)→R j ∧ j≠q ∧ j≠b)) ∧
      (d=2→∃ z dh,step g a ((ah+2)%4)=some (z,dh)) ∧
      (d≠2→g.sweep p ((h+d)%4) h 1=some (eventsAt g.rows p ((h+d)%4) h) ∧
        ∀ ev∈eventsAt g.rows p ((h+d)%4) h,∀ j,ev.cell=some j→ R j)

theorem halo_ready {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh : Nat}
    (HG : HaloGeometry R g p h a ah) (HB : HaloBoard R s p a e v)
    (G : Sentinel g s e eh v vh)
    (hP : s.player=p) (hS : s.status=0)
    (hp : s.cells[p]! =⟨1,h⟩) (ha : s.cells[a]! =⟨103,ah⟩) :
    TransportReady g s p h a ah e eh v vh := by
  have hscan : scan g s p=[(a,ah,103)] :=
    scan103_local HG.positive hp ha HG.ahead (fun b bh he=>
      let h:=HG.forward b bh he
      HB.empty b h.1 h.2.1 h.2.2.1)
  let C : Carrier g s p h a ah :=
    ⟨hP,hS,HB.bound p HG.heroMem,HB.bound a HG.heartMem,HG.distinct,hp,ha,
      HG.heading,HG.heartHeading,HG.ahead,hscan⟩
  refine ⟨C,G,HB.remote p HG.heroMem,HB.remote a HG.heartMem,?_,?_⟩
  · intro b bh he
    obtain ⟨hm,hbp,hba,hbh,hstop⟩:=HG.forward b bh he
    exact ⟨HB.empty b hm hbp hba,hbh,HB.remote b hm,
      forward_halo_scan HB HG.positive HG.heroMem HG.heartMem hm HG.distinct hbp hba he hstop⟩
  · intro d hd hd0 q td he
    obtain ⟨hq,hqp,hqa,hT,hR,hSide⟩:=HG.other d hd hd0 q td he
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

/-- In any level, every live carrier in a protected empty three-cell
halo follows precisely the fast pose rule; arbitrary remote stock is
irrelevant to its action and settlement. -/
theorem halo_transport_exact {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d : Nat}
    (HG : HaloGeometry R g p h a ah) (HB : HaloBoard R s p a e v)
    (G : Sentinel g s e eh v vh)
    (hP : s.player=p) (hS : s.status=0)
    (hp : s.cells[p]! =⟨1,h⟩) (ha : s.cells[a]! =⟨103,ah⟩) (hd : d<4) :
    livePose (transition g s d)=.ok (poseStep g p h d) :=
  actual_poseStep (halo_ready HG HB G hP hS hp ha) hd

end HyperbolicBugma.HaloTransport
