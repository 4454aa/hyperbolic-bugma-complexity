import LongTerminalReturn
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
attribute [local irreducible] CrossingTheorems.next closed lookup parents fastAuditOK rootState terminalOK cleanWitness longGeometry longRows longSweeps inventory cleanInventory core cells tails cutPoses returnedStock cutIndexLong beyond legal
theorem long_lock_return {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4)
    {rev : Bool} {root s : State} (hs : rootState r i rev=some root) {n j : Nat}
    (run : CrossingTheorems.Run longGeometry root rev isCut (some s) n)
    (hj : cutIndexLong s=some j) :
    beyond s=false ∧ ∃ t, returnedStock r i j s=some t ∧ t∈inventory := by
  obtain ⟨ls,hroot,hc,_,ht,_⟩ := audited_root hr hi hs
  have hroot' : lookup ls none=some ⟨none,0,none⟩ := of_decide_eq_true hroot
  have w : Walk (CrossingTheorems.next longGeometry root rev isCut) none (some s) n := CrossingTheorems.run_to_walk (g:=longGeometry) (root:=root) (rev:=rev) (cut:=isCut) hc hroot run
  obtain ⟨a,ha,_⟩ := walk_bound (next:=CrossingTheorems.next longGeometry root rev isCut) (ls:=ls) hc w hroot'
  obtain ⟨hm,hv⟩ := lookup_mem ha
  have h : terminalOK r i a=true := List.all_eq_true.mp ht a hm
  exact terminal_return hv hj h
end HyperbolicBugma.LongLock
