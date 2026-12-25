import LongAuditedRoot
import LongCheckedOption
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxHeartbeats 100000
set_option maxRecDepth 300
attribute [local irreducible] CrossingTheorems.next closed lookup parents fastAuditOK rootState terminalOK cleanWitness longGeometry longRows longSweeps inventory cleanInventory core cells tails cutPoses returnedStock cutIndexLong beyond legal
theorem terminal_match_eq (o:Option Stock) : terminalOK.match_1 (fun _=>Bool) o (fun _=>false) (fun ret=>inventory.any (fun k=>decide (k=ret))) = checked_option.match_1 (fun _=>Bool) o (fun _=>false) (fun t=>inventory.any (fun k=>decide (k=t))) := by
  cases o <;> rfl
theorem terminal_return {r : Stock} {i j : Nat} {a : Label} {s : State}
 (hv:a.vertex=some s) (hj:cutIndexLong s=some j) (h:terminalOK r i a=true) :
 beyond s=false ∧ ∃ t, returnedStock r i j s=some t ∧ t∈inventory := by
  apply checked_option (beyond s) (returnedStock r i j s) inventory
  unfold terminalOK at h
  rw [hv] at h
  simp only [hj] at h
  rw [terminal_match_eq] at h
  exact h
end HyperbolicBugma.LongLock
