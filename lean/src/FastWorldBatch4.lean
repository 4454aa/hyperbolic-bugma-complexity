import WorldFastRegionMemo
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldBatch4Verified : directWorldBatch 4=true := by
  rw [←regionWorldBatch_eq]
  native_decide
end HyperbolicBugma.GlobalTransport
