import MaskedGroupAudit
import QuickQueryWire
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

def quickGroupWindow (T : ThinNetwork) (gi u : Nat) : Bool :=
  zoneThin T groups[gi]! (u/4) && (quickQueryPoints T.atlas u).all (windowQuery groups[gi]!)
theorem quick_group_window_eq (T:ThinNetwork) (gi:Nat) : quickGroupWindow T gi=groupWindow T gi := by
  funext u
  unfold quickGroupWindow groupWindow
  rw [quickQueryPoints_eq]

def quickWindowCache (T:ThinNetwork) (C:ThinCache) (gi:Nat) : ThinWindowCache :=
  let seen:=sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi)
  (Array.range (sp T)).map (fun u=>if seen[u]! || T.ports.contains u then some (quickGroupWindow T gi u) else none)
theorem quick_window_cache_eq (T:ThinNetwork) (C:ThinCache) (gi:Nat) : quickWindowCache T C gi=thinWindowCache T C gi := by
  unfold quickWindowCache thinWindowCache
  rw [quick_group_window_eq]

def quickMaskedGroup (T:ThinNetwork) (C:ThinCache) (gi:Nat) : Bool :=
  let W:=quickWindowCache T C gi
  (rootsOfGroup gi).all (thinSparseRoot T C W gi)
theorem quick_masked_group_eq (T:ThinNetwork) (C:ThinCache) (gi:Nat) : quickMaskedGroup T C gi=thinSparseGroup T C gi := by
  unfold quickMaskedGroup thinSparseGroup
  rw [quick_window_cache_eq]

def fastMaskedBatch (ids:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>ids.all (fun gi=>let C:=groupMaskCache T gi;quickMaskedGroup T C gi && fastGroupAudit T C gi)
theorem fast_masked_batch_eq (ids:List Nat) : fastMaskedBatch ids=groupAuditBatch ids := by
  unfold fastMaskedBatch groupAuditBatch
  simp only [quick_masked_group_eq]
  cases h : buildThin (periodicAtlas 4) <;> rfl
end HyperbolicBugma.GlobalTransport
