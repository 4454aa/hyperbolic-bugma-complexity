import ForwardEnemyScan
import CarrierSettlement
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame
set_option maxHeartbeats 1000000

/-- A forward move with blank destination may have the stationary enemy
as the following scan stopper. No enemy is written and none is damaged. -/
theorem forward_nonheart_move {g : Geometry} {s : State}
    {p h a ah b bh e eh v vh : Nat} (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh)
    (hs : step g a ah=some (b,bh)) (hb : b<s.cells.size) (hb0 : s.cells[b]!.id=0)
    (hpG : p≠e ∧ p≠v) (haG : a≠e ∧ a≠v) (hbG : b≠e ∧ b≠v)
    (hbp : b≠p) (hba : b≠a) (hbh : bh<4)
    (hnext : ∀ j jh,step g b bh=some (j,jh)→j≠a ∧ j≠b)
    (hstop : ∀ j jh,step g b bh=some (j,jh)→j<s.cells.size ∧ heart s.cells[j]!.id=false) :
    let t:=movedHero (movedHeart s a b bh) p a ah
    transition g s 0=.ok (some t) ∧ Carrier g t a ah b bh ∧
    Sentinel g t e eh v vh ∧ t.cells.size=s.cells.size := by
  let t:=movedHero (movedHeart s a b bh) p a ah
  have hsz : t.cells.size=s.cells.size := by rw [movedHero_size,movedHeart_size]
  have hhero : t.cells[a]! =⟨1,ah⟩ := movedHero_cell (by rw [movedHeart_size];exact C.aBound)
  have hheart : t.cells[b]! =⟨103,bh⟩ := by
    unfold t
    rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm hbp) (Ne.symm hba)]
    exact movedHeart_cell hb (Ne.symm hba)
  have hscan : scan g t a=[(b,bh,103)] := by
    refine scan103_nonheart G.sizePos hhero hheart hs ?_
    intro j jh hj
    obtain ⟨hjB,hjStop⟩:=hstop j jh hj
    obtain ⟨hja,hjb⟩:=hnext j jh hj
    by_cases he : j=p
    · subst j
      unfold t
      have hp : p<(movedHeart s a b bh).cells.size := by rwa [movedHeart_size]
      unfold movedHero
      change heart (write (clear (movedHeart s a b bh) p) a 1 ah).cells[p]!.id=false
      rw [write_outside (by rwa [clear_size]) (Ne.symm C.distinct),clear,write_read hp]
      simp [heart]
    · unfold t
      rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm he) (Ne.symm hja),
        movedHeart_outside hjB (Ne.symm hja) (Ne.symm hjb)]
      exact hjStop
  have C' : Carrier g t a ah b bh :=
    ⟨movedHero_player _ _ _ _,by rw [movedHero_status,movedHeart_status,C.status],by rw [hsz];exact C.aBound,
     by rwa [hsz],Ne.symm hba,hhero,hheart,C.attachedHeadingBound,hbh,hs,hscan⟩
  exact ⟨forward_live C G hs hb0 hbh hpG haG hbG hscan,C',
      sentinel_moved_hero (sentinel_moved_heart G haG hbG) hpG haG,hsz⟩
end HyperbolicBugma.HaloTransport
