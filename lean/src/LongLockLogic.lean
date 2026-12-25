import LongLockLogicCore
import LongLockSafety

namespace HyperbolicBugma.LongLockLogic
open HyperbolicBugma.Game HyperbolicBugma.LongLock
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses

/-- Actual first returns, with both root orientations and no length bound. -/
def visit (r : Stock) (i j : Nat) (t : Stock) : Prop :=
  ∃ rev root s n, rootState r i rev=some root ∧
    CrossingTheorems.Run longGeometry root rev isCut (some s) n ∧
    cutIndexLong s=some j ∧ returnedStock r i j s=some t

theorem visit_sound {r t : Stock} {i j : Nat}
    (hr : r∈inventory) (hi : i<4) (h : visit r i j t) :
    t∈inventory ∧
    ((j=i ∧ label t=label r) ∨
      (j=i^^^2 ∧ allowed (label r) i ∧ label t=flip (label r) i)) := by
  obtain ⟨rev,root,s,n,hs,hRun,hj,ht⟩ := h
  obtain ⟨_,q,hq,hmem⟩ := long_lock_return hr hi hs hRun hj
  rw [ht] at hq
  cases hq
  exact ⟨hmem,return_label ht⟩

theorem clean_subset : cleanInventory.all (fun r=>inventory.contains r)=true := by
  native_decide

theorem clean_is_inventory {r : Stock} (h : r∈cleanInventory) : r∈inventory := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp clean_subset r h)

theorem visit_complete {r : Stock} {i : Nat} (hi : i<4)
    (hc : r∈cleanInventory) (ha : allowed (label r) i) :
    ∃ t, t∈cleanInventory ∧ label t=flip (label r) i ∧ visit r i (i^^^2) t := by
  have hr := clean_is_inventory hc
  obtain ⟨root,hs⟩ := root_exists hr hi false
  obtain ⟨s,n,hRun,j,t,hj,hne,_,ht,htc⟩ :=
    long_lock_witness hr hi hc ((legal_iff r i).mpr ha) hs
  rcases return_label ht with h|h
  · exact False.elim (hne h.1)
  · rw [h.1] at hj
    rw [h.1] at ht
    exact ⟨t,htc,h.2.2,false,root,s,n,hs,hRun,hj,ht⟩

theorem clean_label_checked :
    ∀ (b t : Fin 2), cleanInventory.any (fun r=>r.b==b.val && r.t==t.val)=true := by native_decide

theorem clean_label_exists (b t : Fin 2) :
    ∃ r, r∈cleanInventory ∧ label r=(b.val,t.val) := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (clean_label_checked b t)
  simp [Bool.and_eq_true] at h
  exact ⟨r,hr,by simp [label,h.1,h.2]⟩

end HyperbolicBugma.LongLockLogic
