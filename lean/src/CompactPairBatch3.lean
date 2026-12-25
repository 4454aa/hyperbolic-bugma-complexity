import CompactPairBatchDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem compactPairBatch3_verified : compactPairBatchAudit 3=true := by native_decide
end HyperbolicBugma.ReadAudit
