import LateralSettlement
import EmptyFastBridge

namespace HyperbolicBugma.CarrierProjection
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.LateralSettlement
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.EmptySweepExact
open HyperbolicBugma.RoomTransport

def livePose : Except String (Option State)→Except String (Option (Nat×Nat))
  | .error e=>.error e
  | .ok none=>.ok none
  | .ok (some t)=>if t.status==0 then .ok (some (t.player,t.cells[t.player]!.h)) else .ok none

structure ForwardReady (g : Geometry) (s : State) (p a ah b bh e v : Nat) : Prop where
  blank : s.cells[b]!.id=0
  heading : bh<4
  far : b≠e ∧ b≠v
  scan : scan g (movedHero (movedHeart s a b bh) p a ah) a=[(b,bh,103)]

structure TargetReady (g : Geometry) (s : State) (p q td d a b bh e v : Nat) : Prop where
  distinct : b≠q
  far : b≠e ∧ b≠v
  blank : (movedHero s p q ((td+4-d)%4)).cells[b]!.id=0
  scan : scan g (movedHeart (movedHero s p q ((td+4-d)%4)) a b bh) q=[(b,bh,103)]

/-- The only board cells queried by a lateral sweep are its protected
moving heart, the new hero, and empty contact cells. Missing/wall cells
retain the exact sweep failure predicate. -/
def SideReady (g : Geometry) (s : State) (p h q td d a : Nat) : Prop :=
  g.sweep p ((h+d)%4) h 1=some (eventsAt g.rows p ((h+d)%4) h) ∧
  ∀ ev∈eventsAt g.rows p ((h+d)%4) h,∀ x,ev.cell=some x → x≠a →
    ((movedHero s p q ((td+4-d)%4)).cells[x]!.id=0 ↔ x≠q)

structure OtherReady (g : Geometry) (s : State) (p h a ah d q td e v : Nat) : Prop where
  blank : s.cells[q]!.id=0
  distinct : q≠a
  bound : q<s.cells.size
  far : q≠e ∧ q≠v
  target : ∀ b bh,step g q ((td+4-d)%4)=some (b,bh) → TargetReady g s p q td d a b bh e v
  reverse : d=2 → ∃ z dh,step g a ((ah+2)%4)=some (z,dh)
  side : d≠2 → SideReady g s p h q td d a

/-- A finite, board-independent geometric/occupancy contract: all fields
can be checked from the consumed local cells, except the global single
live enemy invariant. There is no hypothesis that the complete
transition agrees with the pose rule. -/
structure TransportReady (g : Geometry) (s : State) (p h a ah e eh v vh : Nat) : Prop where
  carrier : Carrier g s p h a ah
  sentinel : Sentinel g s e eh v vh
  heroFar : p≠e ∧ p≠v
  heartFar : a≠e ∧ a≠v
  forward : ∀ b bh,step g a ah=some (b,bh) → ForwardReady g s p a ah b bh e v
  other : ∀ d<4,d≠0 → ∀ q td,step g p ((h+d)%4)=some (q,td) → OtherReady g s p h a ah d q td e v

def blocked (a q : Nat) (ev : Event) : Bool :=
  match ev.cell with | none=>true | some i=>i != a && i==q

theorem safe_contact_equiv {g : Geometry} {s : State} {p h q td d a : Nat}
    (R : SideReady g s p h q td d a)
    {ev : Event} (hm : ev∈eventsAt g.rows p ((h+d)%4) h) :
    safeEvent (movedHero s p q ((td+4-d)%4)) a ev=!(blocked a q ev) := by
  cases he : ev.cell with
  | none=>simp [safeEvent,blocked,he]
  | some x=>
    by_cases hxa : x=a
    · subst x; simp [safeEvent,blocked,he]
    · have H := R.2 ev hm x he hxa
      by_cases hxq : x=q
      · subst x
        have H0 : (movedHero s p q ((td+4-d)%4)).cells[q]!.id≠0 := by
          intro h; exact (H.mp h) rfl
        have hB : (q==a)=false := by simp [hxa]
        have hBN : (q != a)=true := bne_iff_ne.mpr hxa
        have hZ : ((movedHero s p q ((td+4-d)%4)).cells[q]!.id==0)=false := by simp [H0]
        simp [safeEvent,blocked,he,hB,hBN,hZ]
      · simp [safeEvent,blocked,he,hxa,hxq,H.mpr hxq]

theorem side_noOtherHeart {g : Geometry} {s : State} {p h q td d a : Nat}
    (R : SideReady g s p h q td d a) (hqB : q<s.cells.size)
    {ev : Event} (hm : ev∈eventsAt g.rows p ((h+d)%4) h) :
    noOtherHeart (movedHero s p q ((td+4-d)%4)) a ev := by
  intro x hx hxa
  by_cases hxq : x=q
  · subst x; rw [movedHero_cell hqB]; rfl
  · rw [(R.2 ev hm x hx hxa).mpr hxq]; rfl

theorem all_safe_eq {g : Geometry} {s : State} {p h q td d a : Nat}
    (R : SideReady g s p h q td d a) :
    (eventsAt g.rows p ((h+d)%4) h).all (safeEvent (movedHero s p q ((td+4-d)%4)) a)=
      !((eventsAt g.rows p ((h+d)%4) h).any (blocked a q)) := by
  let es:=eventsAt g.rows p ((h+d)%4) h
  have H (xs : List Event) (h : ∀ e∈xs,e∈es) :
      xs.all (safeEvent (movedHero s p q ((td+4-d)%4)) a)= !(xs.any (blocked a q)) := by
    induction xs with
    | nil=>rfl
    | cons e xs ih=>
      rw [List.all_cons,List.any_cons,safe_contact_equiv R (h e (by simp)),ih (fun e he=>h e (by simp [he]))]
      exact (Bool.not_or ..).symm
  exact H es (fun _ h=>h)

theorem livePose_forward_result {s : State} {p a ah b bh : Nat}
    (hs : s.status=0) (ha : a<s.cells.size) :
    livePose (.ok (some (movedHero (movedHeart s a b bh) p a ah))) = .ok (some (a,ah)) := by
  simp only [livePose]
  rw [movedHero_status,movedHeart_status,hs,movedHero_player]
  rw [movedHero_cell (by rwa [movedHeart_size])]
  rfl

theorem livePose_side_result {s : State} {p q nh a b bh : Nat}
    (hs : s.status=0) (hq : q<s.cells.size) (ha : a≠q) (hb : b≠q) :
    livePose (.ok (some (movedHeart (movedHero s p q nh) a b bh)))=.ok (some (q,nh)) := by
  simp only [livePose]
  rw [movedHeart_status,movedHero_status,hs,movedHeart_player,movedHero_player,
    movedHeart_outside (by rwa [movedHero_size]) ha hb,movedHero_cell hq]
  rfl

theorem livePose_dead (s : State) (q : Nat) :
    livePose (.ok (some {clear s q with status:=2}))=.ok none := rfl

theorem poseStep_missing {g : Geometry} {p h d : Nat}
    (hq : step g p ((h+d)%4)=none) : poseStep g p h d=none := by simp [poseStep,hq,bind,Option.bind]

theorem poseStep_known {g : Geometry} {p h d a ah q td : Nat}
    (hs : step g p h=some (a,ah)) (hq : step g p ((h+d)%4)=some (q,td)) :
    poseStep g p h d=
      match step g q ((td+4-d)%4) with
      | none=>none
      | some _=>if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked a q)
        then none else some (q,((td+4-d)%4)) := by
  unfold poseStep
  simp only [hq,hs,bind,Option.bind]
  change _ = _
  cases ht : step g q ((td+4-d)%4) <;> simp [ht,blocked] <;> rfl

theorem forward_pose {g : Geometry} {s : State} {p h a ah e eh v vh : Nat}
    (R : TransportReady g s p h a ah e eh v vh) :
    livePose (transition g s 0)=.ok (poseStep g p h 0) := by
  have C:=R.carrier
  have hq : step g p ((h+0)%4)=some (a,ah) := by simpa [Nat.mod_eq_of_lt C.headingBound] using C.stepAhead
  rw [poseStep_known C.stepAhead hq]
  rw [show (ah+4-0)%4=ah by have := C.attachedHeadingBound; omega]
  cases hb : step g a ah with
  | none=>
    rw [transition_raw,raw_forward_blocked C hb]
    rfl
  | some z=>
    rcases z with ⟨b,bh⟩
    have B:=R.forward b bh hb
    rw [forward_live C R.sentinel hb B.blank B.heading R.heroFar R.heartFar B.far B.scan,
      livePose_forward_result C.status C.aBound]
    rfl

/-- Complete agreement with the finite pose-step formula for every
direction, including bad directions and side-sweep collision failure,
under independently checkable local occupancy and far-enemy premises. -/
theorem actual_poseStep {g : Geometry} {s : State} {p h a ah e eh v vh d : Nat}
    (R : TransportReady g s p h a ah e eh v vh) (hd : d<4) :
    livePose (transition g s d)=.ok (poseStep g p h d) := by
  by_cases hd0 : d=0
  · subst d; exact forward_pose R
  · have C:=R.carrier
    cases hq : step g p ((h+d)%4) with
    | none=>rw [raw_blocked_stable C hd hq,poseStep_missing hq];rfl
    | some z=>
      rcases z with ⟨q,td⟩
      have Q:=R.other d hd hd0 q td hq
      rw [poseStep_known C.stepAhead hq]
      cases ht : step g q ((td+4-d)%4) with
      | none=>
        rw [no_target_dead C R.sentinel hd hd0 hq Q.blank Q.bound ht R.heroFar Q.far,
          livePose_dead]
      | some z=>
        rcases z with ⟨b,bh⟩
        have B:=Q.target b bh ht
        by_cases hd2 : d=2
        · subst d
          obtain ⟨z,dh,hz⟩:=Q.reverse rfl
          obtain ⟨rest,hr⟩:=ray_head_of_step R.sentinel.sizePos ht
          have hr0 : (ray g q ((td+4-2)%4))[0]?=some (b,bh) := by rw [hr];rfl
          rw [reverse_live C R.sentinel hq Q.blank Q.distinct B.distinct Q.bound hr0 hz B.blank
            R.heroFar Q.far R.heartFar B.far B.scan,
            livePose_side_result C.status Q.bound (Ne.symm Q.distinct) B.distinct]
          rfl
        · have S:=Q.side hd2
          let es:=eventsAt g.rows p ((h+d)%4) h
          let U:=movedHero s p q ((td+4-d)%4)
          have hn : ∀ ev∈es,noOtherHeart U a ev := fun ev hm=>side_noOtherHeart S Q.bound hm
          rw [lateral_stable_live_or_dead C R.sentinel hd hd0 hd2 hq Q.blank Q.distinct B.distinct Q.bound ht
             es S.1 hn B.blank R.heroFar Q.far R.heartFar B.far B.scan]
          change livePose (if es.all (safeEvent U a) then .ok (some (movedHeart U a b bh))
             else .ok (some {clear U q with status:=2})) =
             .ok (if decide (d%2=1) && es.any (blocked a q) then none else some (q,((td+4-d)%4)))
          have hOdd : d%2=1 := by omega
          have hAll : es.all (safeEvent U a)=!(es.any (blocked a q)) := all_safe_eq S
          rw [hAll]
          have hOddB : decide (d%2=1)=true := by simp [hOdd]
          rw [hOddB]
          by_cases he : es.any (blocked a q)=true
          · simp [he,livePose_dead]
          · simp only [he,Bool.false_eq_true,Bool.not_false,Bool.true_and,Bool.not_true,if_true,if_false]
            exact livePose_side_result C.status Q.bound (Ne.symm Q.distinct) B.distinct

end HyperbolicBugma.CarrierProjection
