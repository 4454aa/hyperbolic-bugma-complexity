import RawCarrier
import FinishFrame

namespace HyperbolicBugma.CarrierActions
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame HyperbolicBugma.RawCarrier
open HyperbolicBugma.EmptyPushLocal HyperbolicBugma.EmptySweepExact HyperbolicBugma.WriteFrame
open HyperbolicBugma.FinishFrame

structure Carrier (g : Geometry) (s : State) (p h a ah : Nat) : Prop where
  player : s.player=p
  status : s.status=0
  pBound : p<s.cells.size
  aBound : a<s.cells.size
  distinct : p≠a
  hero : s.cells[p]! =⟨1,h⟩
  attach : s.cells[a]! =⟨103,ah⟩
  headingBound : h<4
  attachedHeadingBound : ah<4
  stepAhead : step g p h=some (a,ah)
  scanOne : scan g s p=[(a,ah,103)]

theorem carrier_heading {g : Geometry} {s : State} {p h a ah : Nat}
    (c : Carrier g s p h a ah) : s.cells[p]!.h=h := by rw [c.hero]

theorem carrier_heart_heading {g : Geometry} {s : State} {p h a ah : Nat}
    (c : Carrier g s p h a ah) : s.cells[a]!.h=ah := by rw [c.attach]

theorem carrier_heart_id {g : Geometry} {s : State} {p h a ah : Nat}
    (c : Carrier g s p h a ah) : s.cells[a]!.id=103 := by rw [c.attach]

theorem movedHero_at_heart (s : State) (p q nh a : Nat) (ha : a<s.cells.size)
    (hp : p≠a) (hq : q≠a) : (movedHero s p q nh).cells[a]! =s.cells[a]! := by
  unfold movedHero
  change (write (clear s p) q 1 nh).cells[a]! =_
  have h' : a<(clear s p).cells.size := by rw [clear_size]; exact ha
  rw [write_outside h' hq]
  exact write_outside ha hp

/-- All actions attempting a missing adjacent cell are illegal. -/
theorem raw_blocked {g : Geometry} {s : State} {p h a ah d : Nat}
    (c : Carrier g s p h a ah) (hd : d<4) (hs : step g p ((h+d)%4)=none) :
    rawTransition g s d=.ok none := by
  unfold rawTransition
  rw [c.player,carrier_heading c,c.status,hs]
  simp [Nat.not_le_of_gt hd]

/-- The common pre-action for nonforward moves into an empty cell.
Only the original player and destination are written before the sweep. -/
theorem raw_into_empty {g : Geometry} {s : State} {p h a ah d q td : Nat}
    (c : Carrier g s p h a ah) (hd : d<4) (hstep : step g p ((h+d)%4)=some (q,td))
    (hq : s.cells[q]!.id=0) :
    rawTransition g s d=rawAfterPush g p h q td d [(a,ah,103)] s := by
  unfold rawTransition
  rw [c.player,carrier_heading c,c.status,hstep,c.scanOne]
  simp [Nat.not_le_of_gt hd,beginPush,hq,heart]

theorem raw_empty_no_target {g : Geometry} {s : State} {p h a ah d q td : Nat}
    (c : Carrier g s p h a ah) (hd : d<4) (hd0 : d≠0)
    (hstep : step g p ((h+d)%4)=some (q,td)) (hq : s.cells[q]!.id=0)
    (ht : (ray g q ((td+4-d)%4))[0]?=none) :
    rawTransition g s d=.ok (some (movedHero s p q ((td+4-d)%4))) := by
  rw [raw_into_empty c hd hstep hq]
  unfold rawAfterPush
  simp only [hq,show enemy 0=false by decide,Bool.false_eq_true,if_false,
    beq_self_eq_true,if_true,beq_iff_eq,hd0]
  change (do let r ← carryLoop g p ((h+d)%4) h d [(a,ah,103)]
                (ray g q ((td+4-d)%4)) [0] ⟨[],movedHero s p q ((td+4-d)%4)⟩
             return some r.snd) = _
  simp [carryLoop,carryEntry,ht,bind,Except.bind,Pure.pure,Except.pure]

theorem raw_lateral_exact {g : Geometry} {s : State} {p h a ah d q td b bh : Nat}
    (c : Carrier g s p h a ah) (hd : d<4) (hd0 : d≠0) (hd2 : d≠2)
    (hstep : step g p ((h+d)%4)=some (q,td)) (hq : s.cells[q]!.id=0) (hqa : q≠a)
    (ht : (ray g q ((td+4-d)%4))[0]?=some (b,bh))
    (es : List Event) (he : g.sweep p ((h+d)%4) h 1=some es)
    (hn : ∀ ev∈es,noOtherHeart (movedHero s p q ((td+4-d)%4)) a ev) :
    rawTransition g s d =
      let u:=movedHero s p q ((td+4-d)%4)
      if es.all (safeEvent u a) && u.cells[b]!.id==0 then .ok (some (movedHeart u a b bh))
      else .ok (some u) := by
  rw [raw_into_empty c hd hstep hq]
  let u:=movedHero s p q ((td+4-d)%4)
  have hu : u.cells[a]! =s.cells[a]! := movedHero_at_heart s p q _ a c.aBound c.distinct hqa
  have hua : u.cells[a]!.id=103 := by rw [hu,carrier_heart_id c]
  have huh : u.cells[a]!.h=ah := by rw [hu,carrier_heart_heading c]
  unfold rawAfterPush
  simp only [hq,show enemy 0=false by decide,Bool.false_eq_true,if_false,
    beq_self_eq_true,if_true,beq_iff_eq,hd0]
  change (do let r ← carryLoop g p ((h+d)%4) h d [(a,ah,103)] (ray g q ((td+4-d)%4)) [0] ⟨[],u⟩
             return some r.snd) = (if es.all (safeEvent u a) && u.cells[b]!.id==0 then .ok (some (movedHeart u a b bh)) else .ok (some u))
  rw [carry_single_side g p ((h+d)%4) h d a ah b bh u _ es hd2 ht hua huh he hn]
  by_cases hc : (es.all (safeEvent u a) && u.cells[b]!.id==0)=true <;>
    simp only [hc,Bool.false_eq_true,if_true,if_false,bind,Except.bind,Pure.pure,Except.pure, MProd.snd]

theorem raw_reverse_exact {g : Geometry} {s : State} {p h a ah q td b bh z dh : Nat}
    (c : Carrier g s p h a ah)
    (hstep : step g p ((h+2)%4)=some (q,td)) (hq : s.cells[q]!.id=0) (hqa : q≠a)
    (ht : (ray g q ((td+4-2)%4))[0]?=some (b,bh))
    (haStep : step g a ((ah+2)%4)=some (z,dh))
    (hb : (movedHero s p q ((td+4-2)%4)).cells[b]!.id=0) :
    rawTransition g s 2 = .ok (some (movedHeart (movedHero s p q ((td+4-2)%4)) a b bh)) := by
  rw [raw_into_empty c (by decide : 2<4) hstep hq]
  let u:=movedHero s p q ((td+4-2)%4)
  have hu : u.cells[a]! =s.cells[a]! := movedHero_at_heart s p q _ a c.aBound c.distinct hqa
  have hua : u.cells[a]!.id=103 := by rw [hu,carrier_heart_id c]
  have huh : u.cells[a]!.h=ah := by rw [hu,carrier_heart_heading c]
  unfold rawAfterPush
  simp only [hq,show enemy 0=false by decide,Bool.false_eq_true,if_false,
    beq_self_eq_true,if_true,show ((2:Nat)==0)=false by decide]
  change (do let r ← carryLoop g p ((h+2)%4) h 2 [(a,ah,103)] (ray g q ((td+4-2)%4)) [0] ⟨[],u⟩
             return some r.snd) = _
  rw [carry_single_axial g p ((h+2)%4) h a ah b bh z dh u _ ht hua huh haStep hb]
  rfl

theorem forward_plan {g : Geometry} {s : State} {p h a ah b bh : Nat}
    (c : Carrier g s p h a ah) (hg : 0<g.rows.size)
    (hs : step g a ah=some (b,bh)) (hb : s.cells[b]!.id=0) (hbh : bh<4) :
    pushPlan g s a ah=some [(a,b,bh)] := by
  have ha := carrier_heart_id c
  have hh := carrier_heart_heading c
  let k:=g.rows.size-1
  have hk : g.rows.size+1=k+2 := by unfold k;omega
  unfold pushPlan
  rw [hk,push_one g s none k a ah b bh (by simp [ha,heart]) (by simp [ha]) (by simp) hs hb]
  rw [hh,show (ah+bh+4-ah)%4=bh by omega]

theorem forward_plan_blocked {g : Geometry} {s : State} {p h a ah : Nat}
    (c : Carrier g s p h a ah) (hs : step g a ah=none) :
    pushPlan g s a ah=none := by
  simp [pushPlan,pushPlanAux,carrier_heart_id c,heart,hs,bind,Option.bind,Pure.pure]

theorem raw_forward_blocked {g : Geometry} {s : State} {p h a ah : Nat}
    (c : Carrier g s p h a ah) (hs : step g a ah=none) :
    rawTransition g s 0=.ok none := by
  unfold rawTransition
  rw [c.player,carrier_heading c,c.status]
  simp [Nat.mod_eq_of_lt c.headingBound,c.stepAhead,beginPush,carrier_heart_id c,heart,forward_plan_blocked c hs]

theorem commit_one_heart {s : State} {a b bh : Nat} (ha : s.cells[a]!.id=103) :
    commitPush s [(a,b,bh)]=movedHeart s a b bh := by simp [commitPush,movedHeart,ha]

theorem raw_forward_exact {g : Geometry} {s : State} {p h a ah b bh : Nat}
    (c : Carrier g s p h a ah) (hg : 0<g.rows.size)
    (hs : step g a ah=some (b,bh)) (hb : s.cells[b]!.id=0) (hbh : bh<4) :
    rawTransition g s 0=.ok (some (movedHero (movedHeart s a b bh) p a ah)) := by
  have H := forward_plan c hg hs hb hbh
  have hi : (movedHeart s a b bh).cells[a]!.id=0 := by
    unfold movedHeart
    have h' : a<(write s b 103 bh).cells.size := by rw [write_size]; exact c.aBound
    rw [clear,write_read h']
    simp
  unfold rawTransition
  rw [c.player,carrier_heading c,c.status]
  simp only [bne_self_eq_false,show ¬ 0≥4 by decide,decide_false,Bool.false_or,Bool.false_eq_true,if_false,
    Nat.add_zero,Nat.mod_eq_of_lt c.headingBound,c.stepAhead,beginPush,carrier_heart_id c,
    show heart 103=true by decide,if_true,H,Option.map_some,commit_one_heart (carrier_heart_id c),
    c.scanOne,rawAfterPush,hi,show enemy 0=false by decide,beq_self_eq_true]
  rw [show (ah+4-0)%4=ah by have := c.attachedHeadingBound; omega]
  simp only [Option.map,commit_one_heart (carrier_heart_id c),hi,show enemy 0=false by decide,Bool.false_eq_true,if_false,beq_self_eq_true,if_true,Pure.pure,Except.pure,movedHero]

end HyperbolicBugma.CarrierActions
