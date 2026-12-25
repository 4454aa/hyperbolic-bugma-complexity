import CompactPairBatchDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem compactPairBatch1_verified : compactPairBatchAudit 1=true := by native_decide
end HyperbolicBugma.ReadAudit
