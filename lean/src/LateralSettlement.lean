import CarrierSettlement
import RoomTransport

namespace HyperbolicBugma.LateralSettlement
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.EmptySweepExact HyperbolicBugma.RoomTransport

theorem ray_none {g : Geometry} {p h : Nat} (hf : 0<g.rows.size)
    (he : step g p h=none) : ray g p h=[] := by
  cases hn : g.rows.size with
  | zero=>omega
  | succ n=>simp [ray,hn,rayAux,he]

theorem scan_empty_first {g : Geometry} {s : State} {p h b bh : Nat}
    (hf : 0<g.rows.size) (hp : s.cells[p]!.id=1) (hh : s.cells[p]!.h=h)
    (ht : step g p h=some (b,bh)) (hb : s.cells[b]!.id=0) :
    scan g s p=[] := by
  obtain ⟨rest,hr⟩ := ray_head_of_step hf ht
  simp [scan,hp,hh,hr,scanAux,hb,heart]

theorem scan_empty_wall {g : Geometry} {s : State} {p h : Nat}
    (hf : 0<g.rows.size) (hh : s.cells[p]!.h=h) (ht : step g p h=none) :
    scan g s p=[] := by
  have hr := ray_none hf ht
  simp [scan,hh,hr,scanAux]

theorem raw_blocked_stable {g : Geometry} {s : State} {p h a ah d : Nat}
    (C : Carrier g s p h a ah) (hd : d<4) (he : step g p ((h+d)%4)=none) :
    transition g s d=.ok none := by rw [transition_raw,raw_blocked C hd he];rfl

theorem no_target_dead {g : Geometry} {s : State}
    {p h a ah d q td e eh v vh : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh) (hd : d<4) (hd0 : d≠0)
    (hstep : step g p ((h+d)%4)=some (q,td)) (hq : s.cells[q]!.id=0)
    (hqB : q<s.cells.size)
    (ht : step g q ((td+4-d)%4)=none)
    (hp : p≠e ∧ p≠v) (hqG : q≠e ∧ q≠v) :
    transition g s d=.ok (some {clear (movedHero s p q ((td+4-d)%4)) q with status:=2}) := by
  have hr : (ray g q ((td+4-d)%4))[0]?=none := by rw [ray_none G.sizePos ht];rfl
  have hs : scan g (movedHero s p q ((td+4-d)%4)) q=[] :=
    scan_empty_wall G.sizePos (by rw [movedHero_cell hqB]) ht
  rw [transition_raw,raw_empty_no_target C hd hd0 hstep hq hr]
  change Except.ok (some (finish g (movedHero s p q ((td+4-d)%4)))) = _
  rw [dead_carrier_after_move G hp hqG hqB hs]

theorem lateral_stable_live_or_dead {g : Geometry} {s : State}
    {p h a ah d q td b bh e eh v vh : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hd : d<4) (hd0 : d≠0) (hd2 : d≠2)
    (hstep : step g p ((h+d)%4)=some (q,td)) (hq : s.cells[q]!.id=0)
    (hqa : q≠a) (hqb : b≠q) (hqB : q<s.cells.size)
    (ht : step g q ((td+4-d)%4)=some (b,bh))
    (es : List Event) (he : g.sweep p ((h+d)%4) h 1=some es)
    (hn : ∀ ev∈es,noOtherHeart (movedHero s p q ((td+4-d)%4)) a ev)
    (hb0 : (movedHero s p q ((td+4-d)%4)).cells[b]!.id=0)
    (hp : p≠e ∧ p≠v) (hqG : q≠e ∧ q≠v) (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v)
    (hs : scan g (movedHeart (movedHero s p q ((td+4-d)%4)) a b bh) q=[(b,bh,103)]) :
    transition g s d =
      let u:=movedHero s p q ((td+4-d)%4)
      if es.all (safeEvent u a) then .ok (some (movedHeart u a b bh))
      else .ok (some {clear u q with status:=2}) := by
  let u:=movedHero s p q ((td+4-d)%4)
  obtain ⟨rest,hr⟩:=ray_head_of_step G.sizePos ht
  have htt : (ray g q ((td+4-d)%4))[0]?=some (b,bh) := by rw [hr];rfl
  have hscanDead : scan g u q=[] :=
    scan_empty_first G.sizePos (by rw [movedHero_cell hqB]) (by rw [movedHero_cell hqB]) ht hb0
  rw [transition_raw,raw_lateral_exact C hd hd0 hd2 hstep hq hqa htt es he hn]
  change (if es.all (safeEvent u a) && u.cells[b]!.id==0 then Except.ok (some (movedHeart u a b bh))
    else Except.ok (some u)).map (Option.map (finish g)) =
    if es.all (safeEvent u a) then .ok (some (movedHeart u a b bh)) else .ok (some {clear u q with status:=2})
  rw [hb0]
  simp only [beq_self_eq_true,Bool.and_true]
  by_cases hgood : es.all (safeEvent u a)=true
  · simp only [hgood,if_true,Except.map,Option.map]
    rw [live_carrier_after_move G hp hqG ha hb (Ne.symm hqa) hqb hqB hs]
  · simp only [hgood,Bool.false_eq_true,if_false,Except.map,Option.map]
    rw [dead_carrier_after_move G hp hqG hqB hscanDead]

end HyperbolicBugma.LateralSettlement
