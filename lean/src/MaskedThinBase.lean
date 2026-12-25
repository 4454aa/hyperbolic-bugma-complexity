import ThinSparseBase
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 1000000

def maskedBaseCache (T : ThinNetwork) (seen : Array Bool) : ThinCache :=
  (Array.range (sp T)).map (fun u=>
    if seen[u]! || T.ports.contains u then some (quickBaseAt T u) else none)

theorem maskedBase_eq (T : ThinNetwork) (seen : Array Bool) (u : Nat) :
    thinCachedBase T (maskedBaseCache T seen) u=baseAt T u := by
  unfold thinCachedBase maskedBaseCache
  rw [←quick_base_eq]
  by_cases hu:u<sp T
  · have H:u<((Array.range (sp T)).map (fun u=>if seen[u]! || T.ports.contains u then some (quickBaseAt T u) else none)).size:=by simp [hu]
    rw [Array.getElem?_eq_getElem H,Array.getElem_map,Array.getElem_range]
    by_cases he : (seen[u]! || T.ports.contains u)=true
    · simp only [he,if_pos]
    · simp only [he,Bool.false_eq_true,if_false]
  · have H:((Array.range (sp T)).map (fun u=>if seen[u]! || T.ports.contains u then some (quickBaseAt T u) else none)).size≤u:=by simp;omega
    rw [Array.getElem?_eq_none H]

theorem maskedNext_eq (T : ThinNetwork) (seen : Array Bool) (root : Nat) :
    thinCachedNext T (maskedBaseCache T seen) root=nextThin T root := by
  funext u
  unfold thinCachedNext nextThin
  simp only [maskedBase_eq]

theorem maskedTable_eq (T : ThinNetwork) (seen : Array Bool) (root : Nat) :
    thinCachedTable T (maskedBaseCache T seen) root=tableThin T root := by
  unfold thinCachedTable tableThin
  rw [maskedNext_eq]
end HyperbolicBugma.GlobalTransport.Thin
