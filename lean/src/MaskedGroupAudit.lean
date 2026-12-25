import MaskedThinBase
import FastGroupExtended
import ThinSparseReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

def groupMaskCache (T:ThinNetwork) (gi:Nat) : ThinCache := maskedBaseCache T (groupSeen T gi)

theorem masked_group_next (T:ThinNetwork) (gi:Nat) : cachedGroupNext T (groupMaskCache T gi) gi = groupNext T gi := by
  funext u
  unfold cachedGroupNext groupNext groupMaskCache
  by_cases he:u=sp T
  · simp only [he,beq_self_eq_true,if_true,maskedNext_eq]
    congr 1
    funext root
    simp [nextThin,quick_root_eq,rootFirst]
  · simp only [he,beq_iff_eq,if_false,maskedBase_eq,quick_base_eq]

theorem masked_group_ref_eq (T:ThinNetwork) (gi:Nat) : thinSparseGroup T (groupMaskCache T gi) gi = thinSparseGroup T (thinBaseCache T) gi := by
  unfold thinSparseGroup
  dsimp only
  have H : thinSparseRoot T (groupMaskCache T gi) (thinWindowCache T (groupMaskCache T gi) gi) gi = thinSparseRoot T (thinBaseCache T) (thinWindowCache T (thinBaseCache T) gi) gi := by
    funext root
    unfold thinSparseRoot groupMaskCache
    simp only [maskedTable_eq,maskedNext_eq,thinCachedTable_eq,thinCachedNext_eq]
    rw [show thinCachedWindowAt T (thinWindowCache T (maskedBaseCache T (groupSeen T gi)) gi) root gi (tableThin T root)=rootWindowThinAt T root groups[gi]! (tableThin T root) from funext (thinCachedWindowAt_eq T _ root gi _),show thinCachedWindowAt T (thinWindowCache T (thinBaseCache T) gi) root gi (tableThin T root)=rootWindowThinAt T root groups[gi]! (tableThin T root) from funext (thinCachedWindowAt_eq T _ root gi _)]
  rw [H]

theorem masked_group_ext_eq (T:ThinNetwork) (gi:Nat) : fastGroupAudit T (groupMaskCache T gi) gi = fastGroupAudit T (thinBaseCache T) gi := by
  unfold fastGroupAudit
  simp only [masked_group_next,cachedGroupNext_eq]

def groupAuditBatch (ids:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>ids.all (fun gi=>let C:=groupMaskCache T gi;thinSparseGroup T C gi && fastGroupAudit T C gi)

theorem groupAuditBatch_sound (ids:List Nat) (h:groupAuditBatch ids=true) :
    match buildThin (periodicAtlas 4) with
    | none=>False
    | some T=>∀ gi∈ids, thinSparseGroup T (thinBaseCache T) gi=true ∧ fastGroupAudit T (thinBaseCache T) gi=true := by
  unfold groupAuditBatch at h
  cases he:buildThin (periodicAtlas 4) with
  | none=>simp [he] at h
  | some T=>
    simp only [he] at h
    intro gi hg
    have H:=List.all_eq_true.mp h gi hg
    simp only [masked_group_ref_eq,masked_group_ext_eq,Bool.and_eq_true] at H
    exact H
end HyperbolicBugma.GlobalTransport
