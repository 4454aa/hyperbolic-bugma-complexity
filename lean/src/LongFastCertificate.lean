import LongFastBatchCore
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.FastAudit
set_option maxHeartbeats 1500000
attribute [local irreducible] longGeometry longRows longSweeps inventory cleanInventory core cells tails cutPoses returnedStock cutIndexLong beyond legal rootState
theorem fast_audit_certificate {r : Stock} {i : Nat} {rev : Bool} {root : State}
    (h : fastAuditOK r i rev=true) (hs : rootState r i rev=some root) :
    ∃ ls, checkRoot ls=true ∧
      closed (CrossingTheorems.next longGeometry root rev isCut) ls=true ∧
      parents (CrossingTheorems.next longGeometry root rev isCut) ls=true ∧
      ls.all (terminalOK r i)=true ∧
      (rev=false → r∈cleanInventory → legal r i=true → ls.any (cleanWitness r i)=true) := by
  unfold fastAuditOK at h
  rw [hs] at h
  cases he : generateLabels (CrossingTheorems.next longGeometry root rev isCut) with
  | error e=>simp [he] at h
  | ok ls=>
    simp only [he,Bool.and_eq_true,Bool.or_eq_true,indexed_closed_eq,indexed_parents_eq] at h
    refine ⟨ls,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,?_⟩
    intro hrev hclean hlegal
    have hmem : cleanInventory.any (fun k => decide (k=r))=true:=List.any_eq_true.mpr ⟨r,hclean,by simp⟩
    rcases h.2 with ho|hw
    · simp [hrev,hmem,hlegal] at ho
    · exact hw
end HyperbolicBugma.LongLock
