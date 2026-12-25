import SafeWireWordAudit
namespace HyperbolicBugma.GlobalTransport
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem safeWireWordCoverageVerified : refWires.all (fun w=>safeWireWords.any (matchWireWord w))=true := by native_decide
end HyperbolicBugma.GlobalTransport
