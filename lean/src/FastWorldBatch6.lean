import WorldPointMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldBatch6Verified : directWorldBatch 6=true := by
  rw [←memoWorldBatch_eq]
  native_decide
end HyperbolicBugma.GlobalTransport
