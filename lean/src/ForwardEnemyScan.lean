import CarrierActions
import RemoteSettlement
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame
set_option maxHeartbeats 1000000

/-- A non-heart, including the real enemy 11, terminates the scan of a
103 carrier just as an empty cell does. -/
theorem scan103_nonheart {g : Geometry} {s : State} {p h a ah : Nat}
    (hf : 0<g.rows.size) (hp : s.cells[p]! =⟨1,h⟩)
    (ha : s.cells[a]! =⟨103,ah⟩) (hs : step g p h=some (a,ah))
    (hstop : ∀ b bh,step g a ah=some (b,bh) → heart s.cells[b]!.id=false) :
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
        obtain ⟨b,bh⟩:=z
        have hb:=hstop b bh ht
        simp only [rayAux,ht,scanAux,ha]
        rw [hb]
        simp [heart]

/-- The carrier cannot push a heart into an enemy. This is the only
phantom forward fast edge near the terminal spur. -/
theorem forward_into_enemy_blocked {g : Geometry} {s : State} {p h a ah e eh v vh bh : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hs : step g a ah=some (e,bh)) : transition g s 0=.ok none := by
  have ha:=carrier_heart_id C
  have hn : g.rows.size+1=(g.rows.size-1)+2 := by have :=G.sizePos;omega
  have hp : pushPlan g s a ah=none := by
    unfold pushPlan
    rw [hn]
    simp [pushPlanAux,ha,heart,hs,G.enemyCell,bind,Option.bind,Pure.pure]
  rw [transition_raw]
  unfold rawTransition
  rw [C.player,carrier_heading C,C.status]
  simp [Nat.mod_eq_of_lt C.headingBound,C.stepAhead,HyperbolicBugma.TransitionFrame.beginPush,ha,heart,hp,Except.map,Option.map]

end HyperbolicBugma.HaloTransport
