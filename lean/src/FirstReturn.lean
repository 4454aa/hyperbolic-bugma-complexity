import FirstReturnBatch0
import FirstReturnBatch1
import FirstReturnBatch2
import FirstReturnBatch3
import FirstReturnBatch4
import FirstReturnBatch5
import FirstReturnBatch6
import FirstReturnBatch7
import FirstReturnClean0
import FirstReturnClean1
import FirstReturnClean2
import FirstReturnClean3
namespace HyperbolicBugma.FirstReturn
theorem first_return_certificates : audit=true := by
  apply combine_audit
  simp [List.range_succ,audit_batch_0,audit_batch_1,audit_batch_2,audit_batch_3,
    audit_batch_4,audit_batch_5,audit_batch_6,audit_batch_7]
theorem clean_crossing_certificates : cleanAudit=true := by
  apply combine_clean
  simp [List.range_succ,clean_batch_0,clean_batch_1,clean_batch_2,clean_batch_3]
end HyperbolicBugma.FirstReturn
