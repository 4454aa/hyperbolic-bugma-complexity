import LongSharedDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem longSharedBatch0_verified : longSharedBatchAudit 0=true := by native_decide
end HyperbolicBugma.ReadAudit
