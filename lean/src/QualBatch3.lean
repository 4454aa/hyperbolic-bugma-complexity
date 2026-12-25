import QualMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem qualGroup3 : qualBatch [3]=true := by rw [←memo_qual_batch_eq]; native_decide
end HyperbolicBugma.GlobalTransport
