import WorldPointMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldBatch5Verified : directWorldBatch 5=true := by
  rw [←memoWorldBatch_eq]
  native_decide
end HyperbolicBugma.GlobalTransport
