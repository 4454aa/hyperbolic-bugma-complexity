import FastWorldFrameVerified
import FastWorldBatch0
import FastWorldBatch1
import FastWorldBatch2
import FastWorldBatch3
import FastWorldBatch4
import FastWorldBatch5
import FastWorldBatch6
import FastWorldBatch7
namespace HyperbolicBugma.GlobalTransport
theorem fastWorldBatchesVerified : worldWireChecked=true := by
  apply directWorldBatches_sound fastWorldFrameVerified
  intro i hi
  have h:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fastWorldBatch0Verified
  · exact fastWorldBatch1Verified
  · exact fastWorldBatch2Verified
  · exact fastWorldBatch3Verified
  · exact fastWorldBatch4Verified
  · exact fastWorldBatch5Verified
  · exact fastWorldBatch6Verified
  · exact fastWorldBatch7Verified
end HyperbolicBugma.GlobalTransport
