import CompactPairBatchDefs
namespace HyperbolicBugma.ReadAudit
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem compactPairBatch0_verified : compactPairBatchAudit 0=true := by native_decide
end HyperbolicBugma.ReadAudit
