import GuardGeometry
namespace HyperbolicBugma.GuardGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
-- The read following the carried h3 at index 17 may be the empty cell 18.
theorem lock_guards19 : wallCheck HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 19 4=true := by native_decide
theorem cross_guards19 : wallCheck HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 19 4=true := by native_decide
end HyperbolicBugma.GuardGeometry
