import MemoRegionGroup
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

def regionMemoGroup (T:ThinNetwork) (C:ThinCache) (gi:Nat) : Bool :=
  let W:=memoRegionCache T C gi
  (rootsOfGroup gi).all (thinSparseRoot T C W gi)
theorem region_memo_group_eq (T:ThinNetwork) (C:ThinCache) (gi:Nat) : regionMemoGroup T C gi=thinSparseGroup T C gi := by
  unfold regionMemoGroup thinSparseGroup
  rw [memo_region_cache_eq,quick_window_cache_eq]

def regionFastAudit (T:ThinNetwork) (C:ThinCache) (gi:Nat) : Bool :=
  let nx:=cachedGroupNext T C gi
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=> !seen[u]! || u≥sp T || T.cut[u/4]!.isSome ||
    (quickExtendedQueries T.atlas u [0,1,2,3]).all (fastWordAllowed gi)) &&
  (groupRoots T gi).all (fun r=>(quickExtendedQueries T.atlas T.ports[r]! [if r%2=0 then 2 else 0]).all (fastWordAllowed gi))
theorem region_fast_audit_eq (T:ThinNetwork) (C:ThinCache) (gi:Nat) : regionFastAudit T C gi=fastGroupAudit T C gi := by
  unfold regionFastAudit fastGroupAudit
  rw [show fastWordAllowed gi=wordAllowed gi from funext (fast_word_allowed_eq gi)]

def regionMaskedBatch (ids:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>ids.all (fun gi=>let C:=groupMaskCache T gi;regionMemoGroup T C gi && regionFastAudit T C gi)
theorem region_masked_batch_eq (ids:List Nat) : regionMaskedBatch ids=groupAuditBatch ids := by
  unfold regionMaskedBatch groupAuditBatch
  simp only [region_memo_group_eq,region_fast_audit_eq]
  cases h:buildThin (periodicAtlas 4) <;> rfl
end HyperbolicBugma.GlobalTransport
