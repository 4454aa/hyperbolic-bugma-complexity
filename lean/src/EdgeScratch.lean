import ContactBound
import SweepScratchBound

/-! Uniform polynomial storage of the actual exact sweep and subsequent
simultaneous displacement, for every geometry supplied as an open frame
vector (not only finite gadget fixtures). -/
namespace HyperbolicBugma.EdgeScratch
open HyperbolicBugma.FullState HyperbolicBugma.FullRules
open HyperbolicBugma.FullGeometry HyperbolicBugma.ContactBound
open HyperbolicBugma.SweepScratchBound
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep

theorem ranked_length (xs : List (Vec × Root × Root)) :
    (ranked xs).length=xs.length := by
  unfold ranked
  simp

theorem sorted_length {n : Nat} (fs : Vector Frame n) (F : Frame)
    (es : List CanonicalEvent) : (sortedEvents fs F es).length=es.length := by
  unfold sortedEvents
  simp

theorem short_bound (k : Nat) : (shortEvents k).length≤1000000 := by
  unfold shortEvents shortWork sweepWork
  rw [ranked_length]
  exact (by simpa using sweepItems_bound k (fun _ => true) 50000 ⟨[northStart k],[],[]⟩)

local notation "𝓜" n => (1000000+20*(4*n+1))

theorem exactSweep_bound {n : Nat} (fs : Vector Frame n) (p : Fin n)
    (d h : Facing) (k : Nat) : (exactSweep fs p d h k).length≤𝓜 n := by
  unfold exactSweep
  rw [sorted_length]
  split
  · have H := short_bound k
    omega
  · rw [ranked_length]
    have H := long_items_bound fs (base fs[p] d h) k
    omega

/-- The moving-object index list of the actual rule has quadratic length.
The bits per position are logarithmic and each board is linear. -/
theorem exactSweep_moved_bound {n : Nat} (fs : Vector Frame n) (f : Fin n→Option (Fin 7))
    (s t : State n) (a b : Fin n) (d h : Facing) (k : Nat) (ms : List (Fin n))
    (ok : sweepApply (build fs f) s a b (exactSweep fs a d h k)=some (t,ms)) :
    ms.length≤(𝓜 n)*(n+1) := by
  have H := sweepApply_moved_bound (build fs f) s a b (exactSweep fs a d h k) ok
  exact Nat.le_trans H (Nat.mul_le_mul_right _ (exactSweep_bound fs a d h k))

end HyperbolicBugma.EdgeScratch
