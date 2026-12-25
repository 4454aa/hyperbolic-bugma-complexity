import LongFastBatch0
import LongFastBatch1
import LongFastBatch2
import LongFastBatch3
namespace HyperbolicBugma.LongLock
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
attribute [local irreducible] longFastBatch
theorem all_long_fast_verified : allFastAudit=true := by
  apply combine_long_fast
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  have hd : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hd with hi0|hi1|hi2|hi3
  · rw [hi0]; exact long_fast_batch_0
  · rw [hi1]; exact long_fast_batch_1
  · rw [hi2]; exact long_fast_batch_2
  · rw [hi3]; exact long_fast_batch_3
end HyperbolicBugma.LongLock
