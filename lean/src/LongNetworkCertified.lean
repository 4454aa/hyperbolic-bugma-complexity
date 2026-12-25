import LongNetworkCert
import LongStrictAll
import LongActualAllSome
namespace HyperbolicBugma.LongNetworkCertified
open HyperbolicBugma.GuardGeometry HyperbolicBugma.LongContextData
open HyperbolicBugma.LongContextBridgeCert

/-- Every actual chart context is now obtained without a user-supplied
finite audit hypothesis: all four native batches are checked. -/
theorem actual_of_context {A ts G r i rev s Root Cut}
    (H:ContextData A ts G r i rev s Root Cut) :
    ActualLockContext A ts G r i rev s Root Cut :=
  ContextData.actual H longStrictAll

#print axioms actual_of_context
#print axioms HyperbolicBugma.LongNetworkCert.long_module_cert
#print axioms HyperbolicBugma.LongNetworkCert.long_clean_board
end HyperbolicBugma.LongNetworkCertified
