import RegionMaskedGroup
import EarlyThinBase
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

def earlyGroupNext (T:ThinNetwork) (gi u:Nat) : List Nat :=
  if u==sp T then (groupRoots T gi).flatMap (earlyRootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (earlyBaseAt T u).map Prod.snd
theorem early_group_next_eq (T:ThinNetwork) (gi:Nat) : earlyGroupNext T gi=groupNext T gi := by
  funext u
  unfold earlyGroupNext groupNext
  simp only [early_base_eq,show earlyRootFirst T=quickRootFirst T from funext (early_root_eq T)]

def earlyGroupMaskCache (T:ThinNetwork) (gi:Nat) : ThinCache :=
  earlyMaskedBaseCache T (sparseReachBool (sp T+2) (sp T) (earlyGroupNext T gi))
theorem early_group_cache_eq (T:ThinNetwork) (gi:Nat) : earlyGroupMaskCache T gi=groupMaskCache T gi := by
  unfold earlyGroupMaskCache groupMaskCache groupSeen
  rw [early_masked_cache_eq,early_group_next_eq]

def earlyRegionMaskedBatch (ids:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>ids.all (fun gi=>let C:=earlyGroupMaskCache T gi;regionMemoGroup T C gi && regionFastAudit T C gi)
theorem early_region_batch_eq (ids:List Nat) : earlyRegionMaskedBatch ids=groupAuditBatch ids := by
  unfold earlyRegionMaskedBatch
  rw [←region_masked_batch_eq]
  unfold regionMaskedBatch
  simp only [early_group_cache_eq]
  cases h:buildThin (periodicAtlas 4) <;> rfl
end HyperbolicBugma.GlobalTransport
