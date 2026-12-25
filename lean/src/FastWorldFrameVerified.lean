import FastWorldBatches
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 0 in
theorem fastWorldFrameVerified : (List.range 32).all wireRefFrameOK=true := by native_decide
end HyperbolicBugma.GlobalTransport
