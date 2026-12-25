import GoalInitialIndex
import InitialInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.ReadAudit HyperbolicBugma.LockCheck
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames lockFrame

theorem goal_centers_distinct : goalCells[0]! ≠ goalCells[1]! := by native_decide

theorem goal_slot_distinct {n e v : Nat}
    (he : (pFrames n)[e]!.c0=goalCells[0]!) (hv : (pFrames n)[v]!.c0=goalCells[1]!) :
    e≠v := by
  intro heq;subst v
  exact goal_centers_distinct (he.symm.trans hv)

/-- Every concrete slot of a compact module, including its inventory
and its entry carrier, is distinct from both final goal slots. -/
theorem compact_goal_slot_disjoint {n l b p e v : Nat}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hp : compactSlot p)
    (he : (pFrames n)[e]!.c0=goalCells[0]!) (hv : (pFrames n)[v]!.c0=goalCells[1]!) :
    compactIndex n l b p≠e ∧ compactIndex n l b p≠v := by
  have hframe:=compact_frame_at hn hl hb hp.1 hp.2
  have hdis:=goal_disjoint_core (l:=l) hb hp.2
  constructor
  · intro h;rw [h] at hframe
    exact hdis.1 (hframe.2.symm.trans he)
  · intro h;rw [h] at hframe
    exact hdis.2 (hframe.2.symm.trans hv)

theorem initial_stock_goal_disjoint {n q id h e v : Nat} (hn : 3≤n)
    (he : (pFrames n)[e]!.c0=goalCells[0]!) (hv : (pFrames n)[v]!.c0=goalCells[1]!)
    (hm : (q,id,h)∈initialPlacedStock n) : q≠e ∧ q≠v := by
  obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hm
  have hi':=List.mem_range.mp hi
  obtain ⟨p,hp,heq⟩:=placed_stock_slot (initial_seed_mem (by omega : i%2<2)) hx
  rw [heq]
  exact compact_goal_slot_disjoint hn (by omega : i/2<n) (by omega : i%2<2) hp he hv

theorem initial_carrier_goal_disjoint {n e v : Nat} (hn : 3≤n)
    (he : (pFrames n)[e]!.c0=goalCells[0]!) (hv : (pFrames n)[v]!.c0=goalCells[1]!) :
    (compactIndex n 0 0 240≠e ∧ compactIndex n 0 0 240≠v) ∧
    (compactIndex n 0 0 241≠e ∧ compactIndex n 0 0 241≠v) :=
  ⟨compact_goal_slot_disjoint hn (by omega : 0<n) (by decide : 0<2) carrier_slots_checked.1 he hv,
   compact_goal_slot_disjoint hn (by omega : 0<n) (by decide : 0<2) carrier_slots_checked.2 he hv⟩

end HyperbolicBugma.GlobalTransport
