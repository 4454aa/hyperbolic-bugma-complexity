import CarrierActions
import RemoteSettlement

namespace HyperbolicBugma.CarrierSettlement
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame

theorem sentinel_moved_hero {g : Geometry} {s : State}
    {e eh v vh p q nh : Nat} (G : Sentinel g s e eh v vh)
    (hp : p≠e ∧ p≠v) (hq : q≠e ∧ q≠v) :
    Sentinel g (movedHero s p q nh) e eh v vh :=
  sentinel_player_change (sentinel_write_not_enemy (sentinel_clear G hp.1 hp.2)
    hq.1 hq.2 (by decide))

theorem sentinel_moved_heart {g : Geometry} {s : State}
    {e eh v vh a b bh : Nat} (G : Sentinel g s e eh v vh)
    (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v) :
    Sentinel g (movedHeart s a b bh) e eh v vh :=
  sentinel_clear (sentinel_write_not_enemy G hb.1 hb.2 (by decide)) ha.1 ha.2

theorem movedHero_size (s : State) (p q nh : Nat) :
    (movedHero s p q nh).cells.size=s.cells.size := by simp [movedHero,write_size,clear_size]

theorem movedHeart_size (s : State) (a b bh : Nat) :
    (movedHeart s a b bh).cells.size=s.cells.size := by simp [movedHeart,write_size,clear_size]

theorem movedHero_player (s : State) (p q nh : Nat) :
    (movedHero s p q nh).player=q := rfl

theorem movedHeart_player (s : State) (a b bh : Nat) :
    (movedHeart s a b bh).player=s.player := rfl

theorem movedHero_status (s : State) (p q nh : Nat) :
    (movedHero s p q nh).status=s.status := rfl

theorem movedHeart_status (s : State) (a b bh : Nat) :
    (movedHeart s a b bh).status=s.status := rfl

theorem movedHero_cell {s : State} {p q nh : Nat} (hq : q<s.cells.size) :
    (movedHero s p q nh).cells[q]! = ⟨1,nh⟩ := by
  have hq' : q<(clear s p).cells.size := by rwa [clear_size]
  unfold movedHero
  change (write (clear s p) q 1 nh).cells[q]! = _
  rw [write_read hq']
  simp

theorem movedHeart_cell {s : State} {a b bh : Nat} (hb : b<s.cells.size) (ha : a≠b) :
    (movedHeart s a b bh).cells[b]! =⟨103,bh⟩ := by
  unfold movedHeart clear
  have hb' : b<(write s b 103 bh).cells.size := by rwa [write_size]
  rw [write_outside hb' ha,write_read hb]
  simp

theorem movedHeart_outside {s : State} {a b bh j : Nat}
    (hj : j<s.cells.size) (ha : a≠j) (hb : b≠j) :
    (movedHeart s a b bh).cells[j]! =s.cells[j]! := by
  unfold movedHeart clear
  have hj' : j<(write s b 103 bh).cells.size := by rwa [write_size]
  rw [write_outside hj' ha,write_outside hj hb]

theorem movedHero_outside {s : State} {p q nh j : Nat}
    (hj : j<s.cells.size) (hp : p≠j) (hq : q≠j) :
    (movedHero s p q nh).cells[j]! =s.cells[j]! := by
  unfold movedHero
  change (write (clear s p) q 1 nh).cells[j]! =_
  have hj' : j<(clear s p).cells.size := by rwa [clear_size]
  rw [write_outside hj' hq]
  exact write_outside hj hp

/-- Settlement of an unsuccessful transport after moving the hero:
the only additional write is clearing that hero. -/
theorem dead_carrier_after_move {g : Geometry} {s : State}
    {e eh v vh p q nh : Nat} (G : Sentinel g s e eh v vh)
    (hp : p≠e ∧ p≠v) (hq : q≠e ∧ q≠v) (hqB : q<s.cells.size)
    (hs : scan g (movedHero s p q nh) q=[]) :
    finish g (movedHero s p q nh)={clear (movedHero s p q nh) q with status:=2} := by
  apply sentinel_dead (sentinel_moved_hero G hp hq)
  · rw [movedHero_player,movedHero_cell hqB]
  · rw [movedHero_player,hs]; rfl

/-- Settlement of a successful lateral or reverse transport. All remote
parked objects are untouched, and the enemy stays alive. -/
theorem live_carrier_after_move {g : Geometry} {s : State}
    {e eh v vh p q nh a b bh : Nat} (G : Sentinel g s e eh v vh)
    (hp : p≠e ∧ p≠v) (hq : q≠e ∧ q≠v) (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v)
    (hqa : a≠q) (hqb : b≠q) (hqB : q<s.cells.size)
    (hs : scan g (movedHeart (movedHero s p q nh) a b bh) q=[(b,bh,103)]) :
    finish g (movedHeart (movedHero s p q nh) a b bh)=
      movedHeart (movedHero s p q nh) a b bh := by
  have G' := sentinel_moved_heart (bh:=bh) (sentinel_moved_hero (nh:=nh) G hp hq) ha hb
  apply sentinel_live G'
  · rw [movedHeart_player,movedHero_player,movedHeart_outside (by rwa [movedHero_size]) hqa hqb,movedHero_cell hqB]
  · rw [movedHeart_player,movedHero_player,hs]; rfl

theorem live_carrier_forward {g : Geometry} {s : State}
    {e eh v vh p a ah b bh : Nat} (G : Sentinel g s e eh v vh)
    (hp : p≠e ∧ p≠v) (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v)
    (haB : a<s.cells.size)
    (hs : scan g (movedHero (movedHeart s a b bh) p a ah) a=[(b,bh,103)]) :
    finish g (movedHero (movedHeart s a b bh) p a ah)=
      movedHero (movedHeart s a b bh) p a ah := by
  have G' := sentinel_moved_hero (nh:=ah) (sentinel_moved_heart (bh:=bh) G ha hb) hp ha
  apply sentinel_live G'
  · rw [movedHero_player,movedHero_cell (by rwa [movedHeart_size])]
  · rw [movedHero_player,hs]; rfl

/-- Actual stable-state output, not merely matching a projected pose. -/
theorem forward_live {g : Geometry} {s : State}
    {p h a ah b bh e eh v vh : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hstep : step g a ah=some (b,bh)) (hempty : s.cells[b]!.id=0) (hbh : bh<4)
    (hp : p≠e ∧ p≠v) (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v)
    (hs : scan g (movedHero (movedHeart s a b bh) p a ah) a=[(b,bh,103)]) :
    transition g s 0=.ok (some (movedHero (movedHeart s a b bh) p a ah)) := by
  rw [transition_raw,raw_forward_exact C G.sizePos hstep hempty hbh]
  simp [Except.map,Option.map,live_carrier_forward G hp ha hb C.aBound hs]

theorem reverse_live {g : Geometry} {s : State}
    {p h a ah q td b bh z dh e eh v vh : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hstep : step g p ((h+2)%4)=some (q,td)) (hq : s.cells[q]!.id=0)
    (hqa : q≠a) (hqb : b≠q) (hqB : q<s.cells.size)
    (ht : (ray g q ((td+4-2)%4))[0]?=some (b,bh))
    (haStep : step g a ((ah+2)%4)=some (z,dh))
    (hblank : (movedHero s p q ((td+4-2)%4)).cells[b]!.id=0)
    (hp : p≠e ∧ p≠v) (hqG : q≠e ∧ q≠v) (ha : a≠e ∧ a≠v) (hb : b≠e ∧ b≠v)
    (hs : scan g (movedHeart (movedHero s p q ((td+4-2)%4)) a b bh) q=[(b,bh,103)]) :
    transition g s 2=.ok (some (movedHeart (movedHero s p q ((td+4-2)%4)) a b bh)) := by
  rw [transition_raw,raw_reverse_exact C hstep hq hqa ht haStep hblank]
  change Except.ok (some (finish g (movedHeart (movedHero s p q ((td+4-2)%4)) a b bh))) = _
  rw [live_carrier_after_move G hp hqG ha hb (Ne.symm hqa) hqb hqB hs]

end HyperbolicBugma.CarrierSettlement
