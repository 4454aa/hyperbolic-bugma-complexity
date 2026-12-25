import LongFastCertificate
import LongFastAll
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
attribute [local irreducible] fastAuditOK rootState longGeometry longRows longSweeps inventory cleanInventory core cells tails cutPoses returnedStock cutIndexLong beyond legal
theorem audit_at {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4) (rev : Bool) :
    fastAuditOK r i rev=true := by
  have h0 : inventory.all (fun r=> (List.range 4).all (fun i=>fastAuditOK r i false && fastAuditOK r i true))=true := all_long_fast_verified
  have h : (List.range 4).all (fun i=>fastAuditOK r i false && fastAuditOK r i true)=true := List.all_eq_true.mp h0 r hr
  have hh : (fastAuditOK r i false && fastAuditOK r i true)=true := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hh
  cases rev
  · exact hh.1
  · exact hh.2

theorem audited_root {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4)
    {rev : Bool} {root : State} (hs : rootState r i rev=some root) :
    ∃ ls, checkRoot ls=true ∧
      closed (CrossingTheorems.next longGeometry root rev isCut) ls=true ∧
      parents (CrossingTheorems.next longGeometry root rev isCut) ls=true ∧
      ls.all (terminalOK r i)=true ∧
      (rev=false → r∈cleanInventory → legal r i=true → ls.any (cleanWitness r i)=true) := fast_audit_certificate (audit_at hr hi rev) hs

end HyperbolicBugma.LongLock
