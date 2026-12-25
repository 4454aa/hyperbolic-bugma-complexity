import WorldFastRegionMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldBatch2Verified : directWorldBatch 2=true := by
  rw [←regionWorldBatch_eq]
  native_decide
end HyperbolicBugma.GlobalTransport
