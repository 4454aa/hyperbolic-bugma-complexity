import QualMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem qualGroup2 : qualBatch [2]=true := by rw [←memo_qual_batch_eq]; native_decide
end HyperbolicBugma.GlobalTransport
