import LongLockReturn
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
attribute [local irreducible] fastAuditOK rootState terminalOK cleanWitness longGeometry longRows longSweeps inventory cleanInventory core cells tails cutPoses returnedStock cutIndexLong beyond legal
theorem long_lock_witness {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4)
    (hclean : r∈cleanInventory) (hlegal : legal r i=true)
    {root : State} (hs : rootState r i false=some root) :
    ∃ s n, CrossingTheorems.Run longGeometry root false isCut (some s) n ∧
      ∃ j t, cutIndexLong s=some j ∧ j≠i ∧
        s.cells[s.player]!.h=cutPoses[j]!.2 ∧ returnedStock r i j s=some t ∧ t∈cleanInventory := by
  obtain ⟨ls,_,_,hp,_,hw⟩ := audited_root hr hi hs
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp (hw rfl hclean hlegal)
  cases hv : a.vertex with
  | none => simp only [cleanWitness,hv,Bool.false_eq_true] at h
  | some s =>
    cases hj : cutIndexLong s with
    | none => simp only [cleanWitness,hv,hj,Bool.false_eq_true] at h
    | some j =>
      cases ht : returnedStock r i j s with
      | none => simp only [cleanWitness,hv,hj,ht,Bool.and_false,Bool.false_eq_true] at h
      | some t =>
        simp only [cleanWitness,hv,hj,ht,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
        obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h.2
        have he' : q=t := of_decide_eq_true he
        have w := parent_witness hp ha
        rw [hv] at w
        exact ⟨s,a.cost,CrossingTheorems.walk_to_run w,j,t,hj,h.1.1,h.1.2,ht,he' ▸ hq⟩



end HyperbolicBugma.LongLock
