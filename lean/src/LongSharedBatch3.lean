import LongSharedDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem longSharedBatch3_verified : longSharedBatchAudit 3=true := by native_decide
end HyperbolicBugma.ReadAudit
