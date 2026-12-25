import LongSharedDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem longSharedBatch2_verified : longSharedBatchAudit 2=true := by native_decide
end HyperbolicBugma.ReadAudit
