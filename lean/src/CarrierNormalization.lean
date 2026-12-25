import CarrierLiveUpdate
import CellList
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.LateralSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport HyperbolicBugma.GuardedScan
open HyperbolicBugma.WriteFrame HyperbolicBugma.CellList

/-- The canonical empty cell is ⟨0,0⟩, never a stale directional value. -/
def EmptyNormalized (s : State) : Prop :=
  ∀ j<s.cells.size,s.cells[j]!.id=0→s.cells[j]!.h=0

theorem normalized_empty_entity {s : State} (H : EmptyNormalized s)
    {j : Nat} (hj : j<s.cells.size) (h0 : s.cells[j]!.id=0) : s.cells[j]! =(default : Entity) := by
  have hh:=H j hj h0
  cases he : s.cells[j]! with
  | mk id h=>
    simp only [he,Entity.id,Entity.h] at h0 hh
    subst id;subst h;rfl

theorem normalized_write {s : State} (H : EmptyNormalized s)
    {q id h : Nat} : EmptyNormalized (write s q id h) := by
  intro j hj hz
  have hj' : j<s.cells.size := by rwa [write_size] at hj
  by_cases he : j=q
  · subst j
    rw [write_read hj'] at hz ⊢
    have hi0 : id=0 := by simpa using hz
    simp [hi0]
  · rw [write_outside hj' (Ne.symm he)] at hz ⊢
    exact H j hj' hz

theorem normalized_clear {s : State} (H : EmptyNormalized s) {q : Nat} :
    EmptyNormalized (clear s q) := normalized_write H

theorem normalized_movedHero {s : State} (H : EmptyNormalized s) {p q nh : Nat} :
    EmptyNormalized (movedHero s p q nh) :=
  normalized_write (normalized_clear H)

theorem normalized_movedHeart {s : State} (H : EmptyNormalized s) {a b bh : Nat} :
    EmptyNormalized (movedHeart s a b bh) :=
  normalized_clear (normalized_write H)

theorem normalized_install {s : State} (H : EmptyNormalized s) (o : Object) :
    EmptyNormalized (install s o) := normalized_write H

theorem normalized_fold {s : State} (H : EmptyNormalized s) (xs : List Object) :
    EmptyNormalized (xs.foldl install s) := by
  induction xs generalizing s with
  | nil=>exact H
  | cons a as ih=>exact ih (normalized_install H a)

theorem normalized_replicate (N p : Nat) :
    EmptyNormalized ⟨Array.replicate N default,p,0⟩ := by
  intro j hj hz
  change ((Array.replicate N (default : Entity))[j]!).h=0
  have h : j<(Array.replicate N (default : Entity)).size := hj
  rw [getElem!_pos (Array.replicate N (default : Entity)) j h]
  simp <;> rfl

/-- Exact residual state-cell identity, including empty-cell headings. -/
def fullRestCell (s : State) (p a j : Nat) : Entity :=
  if j=p ∨ j=a then default else s.cells[j]!

theorem full_rest_is_getD {s : State} {p a j : Nat} (H : EmptyNormalized s)
    (hj : j<s.cells.size) :
    fullRestCell s p a j=(restCell s p a j).getD default := by
  unfold fullRestCell restCell
  by_cases hp : j=p
  · simp [hp]
  · by_cases ha : j=a
    · simp [hp,ha]
    · by_cases hz : s.cells[j]!.id=0
      · simp [hp,ha,hz,normalized_empty_entity H hj hz] <;> rfl
      · simp [hp,ha,hz]

theorem rest_exact_equiv {s t : State} {p a q b j : Nat}
    (Hs : EmptyNormalized s) (Ht : EmptyNormalized t)
    (hj : j<s.cells.size) (hsize : t.cells.size=s.cells.size)
    (hr : restCell t q b j=restCell s p a j) :
    fullRestCell t q b j=fullRestCell s p a j := by
  rw [full_rest_is_getD Hs hj,full_rest_is_getD Ht (by rwa [hsize]),hr]

/-- In canonical states, the stationary inventory plus the two exact
active objects, player, status and dimensions determine the whole State. -/
theorem state_eq_carrier_rest {g : Geometry} {s t : State} {p h a ah : Nat}
    (Cs : Carrier g s p h a ah) (Ct : Carrier g t p h a ah)
    (Hs : EmptyNormalized s) (Ht : EmptyNormalized t)
    (hsz : t.cells.size=s.cells.size)
    (hr : ∀ j<s.cells.size,restCell t p a j=restCell s p a j) : t=s := by
  have he : t.cells=s.cells := by
    apply Array.ext hsz
    intro i ht hs
    have hh := rest_exact_equiv Hs Ht hs hsz (hr i hs)
    by_cases hp : i=p
    · subst i;rw [←getElem!_pos t.cells p ht,←getElem!_pos s.cells p hs, Cs.hero,Ct.hero]
    · by_cases ha:i=a
      · subst i;rw [←getElem!_pos t.cells a ht,←getElem!_pos s.cells a hs, Cs.attach,Ct.attach]
      · have hh' : t.cells[i]! =s.cells[i]! := by simpa [fullRestCell,hp,ha] using hh
        rwa [getElem!_pos t.cells i ht,getElem!_pos s.cells i hs] at hh'
  have hpl := Ct.player.trans Cs.player.symm
  have hst := Ct.status.trans Cs.status.symm
  cases t;cases s;simp_all

theorem halo_live_normalized {R : Nat→Prop} {g : Geometry} {s t : State}
    {p h a ah e eh v vh d : Nat} (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (hd : d<4)
    (ht : transition g s d=.ok (some t)) (hl : t.status=0)
    (hnorm : EmptyNormalized s) : EmptyNormalized t := by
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
      exact normalized_movedHero (normalized_movedHeart hnorm)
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
          exact normalized_movedHeart (normalized_movedHero hnorm)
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
            exact normalized_movedHeart (normalized_movedHero hnorm)
          · simp only [Except.ok.injEq,Option.some.injEq] at ht
            subst t
            contradiction


/-- The actual live witness has the normalized board, including all
stationary empty-cell headings. -/
theorem halo_lift_live_normalized {R : Nat→Prop} {g : Geometry} {s : State}
    {p h a ah e eh v vh d q nh : Nat} (HG : HaloGeometry R g p h a ah)
    (HB : HaloBoard R s p a e v) (G : Sentinel g s e eh v vh)
    (C : Carrier g s p h a ah) (hnorm : EmptyNormalized s)
    (hd : d<4) (hp : poseStep g p h d=some (q,nh)) :
    ∃ t,transition g s d=.ok (some t) ∧ EmptyNormalized t ∧
      ∃ b bh,Carrier g t q nh b bh ∧ Sentinel g t e eh v vh ∧ t.cells.size=s.cells.size ∧
        ∀ j<s.cells.size,fullRestCell t q b j=fullRestCell s p a j := by
  obtain ⟨t,ht,b,bh,C',G',hsz,hr⟩:=halo_lift_live HG HB G C hd hp
  have H:=halo_live_normalized HG HB G C hd ht C'.status hnorm
  exact ⟨t,ht,H,b,bh,C',G',hsz,fun j hj=>rest_exact_equiv hnorm H hj hsz (hr j hj)⟩

end HyperbolicBugma.HaloTransport
