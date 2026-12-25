import EarlyTransport
import MaskedThinBase
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 1000000

def earlyThinBaseCache (T : ThinNetwork) : ThinCache :=
  let seen:=sparseReachBool (sp T+2) (sp T) (earlyNextUnion T)
  (Array.range (sp T)).map fun u=>
    if seen[u]! || T.ports.contains u then some (earlyBaseAt T u) else none

theorem early_thin_cache_eq (T : ThinNetwork) : earlyThinBaseCache T=thinBaseCache T := by
  unfold earlyThinBaseCache thinBaseCache
  simp only [show earlyNextUnion T=quickNextUnion T from funext (early_union_eq T),early_base_eq]

def earlyMaskedBaseCache (T : ThinNetwork) (seen : Array Bool) : ThinCache :=
  (Array.range (sp T)).map (fun u=>
    if seen[u]! || T.ports.contains u then some (earlyBaseAt T u) else none)

theorem early_masked_cache_eq (T : ThinNetwork) (seen : Array Bool) :
    earlyMaskedBaseCache T seen=maskedBaseCache T seen := by
  unfold earlyMaskedBaseCache maskedBaseCache
  simp only [early_base_eq]
end HyperbolicBugma.GlobalTransport.Thin
