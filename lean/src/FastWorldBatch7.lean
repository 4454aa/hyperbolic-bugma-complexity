import WorldFastRegionMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldBatch7Verified : directWorldBatch 7=true := by
  rw [←regionWorldBatch_eq]
  native_decide
end HyperbolicBugma.GlobalTransport
