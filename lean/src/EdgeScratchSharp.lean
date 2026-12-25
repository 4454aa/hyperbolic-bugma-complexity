import EdgeScratch

namespace HyperbolicBugma.EdgeScratchSharp
open HyperbolicBugma.FullState HyperbolicBugma.FullRules
open HyperbolicBugma.FullGeometry HyperbolicBugma.ContactBound
open HyperbolicBugma.SweepScratchBound HyperbolicBugma.EdgeScratch
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep

theorem short_template_cardinals :
    (List.range 6).map (fun k => (shortEvents k).length)=[2,3,7,20,51,144] := by native_decide

theorem short_bound_sharp : ∀ k : Fin 6, (shortEvents k.val).length≤144 := by native_decide

theorem exactSweep_bound_sharp {n : Nat} (fs : Vector Frame n) (p : Fin n)
    (d h : Facing) (k : Nat) : (exactSweep fs p d h k).length≤max 144 (20*(4*n+1)) := by
  unfold exactSweep
  rw [sorted_length]
  split
  · rename_i hk
    exact Nat.le_trans (short_bound_sharp ⟨k,by omega⟩) (Nat.le_max_left ..)
  · rw [ranked_length]
    exact Nat.le_trans (long_items_bound fs (base fs[p] d h) k) (Nat.le_max_right ..)

theorem exactSweep_moved_bound_sharp {n : Nat} (fs : Vector Frame n) (f : Fin n→Option (Fin 7))
    (s t : State n) (a b : Fin n) (d h : Facing) (k : Nat) (ms : List (Fin n))
    (ok : sweepApply (build fs f) s a b (exactSweep fs a d h k)=some (t,ms)) :
    ms.length≤(max 144 (20*(4*n+1)))*(n+1) := by
  have H := sweepApply_moved_bound (build fs f) s a b (exactSweep fs a d h k) ok
  exact Nat.le_trans H (Nat.mul_le_mul_right _ (exactSweep_bound_sharp fs a d h k))

end HyperbolicBugma.EdgeScratchSharp
