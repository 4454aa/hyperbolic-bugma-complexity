import LongFastBatchCore
namespace HyperbolicBugma.LongLock
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem long_fast_batch_2 : longFastBatch 2=true := by native_decide
end HyperbolicBugma.LongLock
