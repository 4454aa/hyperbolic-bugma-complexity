import SparseReferenceCheck
import GroupExtendedAudit
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 1000000
abbrev ThinCache := Array (Option (List (Nat×Nat)))

def thinBaseCache (T : ThinNetwork) : ThinCache :=
  let seen:=sparseReachBool (sp T+2) (sp T) (quickNextUnion T)
  (Array.range (sp T)).map (fun u=>
    if seen[u]! || T.ports.contains u then some (quickBaseAt T u) else none)

def thinCachedBase (T : ThinNetwork) (C : ThinCache) (u : Nat) : List (Nat×Nat) :=
  match C[u]? with
  | some (some a)=>a
  | _=>quickBaseAt T u

theorem thinCachedBase_eq (T : ThinNetwork) (u : Nat) : thinCachedBase T (thinBaseCache T) u=baseAt T u := by
  unfold thinCachedBase thinBaseCache
  dsimp only
  rw [←quick_base_eq]
  by_cases hu : u<sp T
  · have H : u<((Array.range (sp T)).map (fun u=>if (sparseReachBool (sp T+2) (sp T) (quickNextUnion T))[u]! || T.ports.contains u then some (quickBaseAt T u) else none)).size := by simp [hu]
    rw [Array.getElem?_eq_getElem H,Array.getElem_map,Array.getElem_range]
    by_cases he : ((sparseReachBool (sp T+2) (sp T) (quickNextUnion T))[u]! || T.ports.contains u)=true
    · simp only [he,if_pos]
    · simp only [he,Bool.false_eq_true,if_false]
  · have H : ((Array.range (sp T)).map (fun u=>if (sparseReachBool (sp T+2) (sp T) (quickNextUnion T))[u]! || T.ports.contains u then some (quickBaseAt T u) else none)).size≤u := by simp;omega
    rw [Array.getElem?_eq_none H]

def thinCachedNext (T : ThinNetwork) (C : ThinCache) (root u : Nat) : List Nat :=
  if u==sp T then
    ((thinCachedBase T C T.ports[root]!).filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd
  else if u≥sp T || T.cut[u/4]!.isSome then [] else
    ((thinCachedBase T C u).map Prod.snd).filter (fun v=>v != T.ports[root]!)

theorem thinCachedNext_eq (T : ThinNetwork) (root : Nat) : thinCachedNext T (thinBaseCache T) root=nextThin T root := by
  funext u
  unfold thinCachedNext nextThin
  simp only [thinCachedBase_eq]

def thinCachedTable (T : ThinNetwork) (C : ThinCache) (root : Nat) : Table :=
  generate (sp T+2) (sp T) (thinCachedNext T C root)

theorem thinCachedTable_eq (T : ThinNetwork) (root : Nat) : thinCachedTable T (thinBaseCache T) root=tableThin T root := by
  unfold thinCachedTable tableThin
  rw [thinCachedNext_eq]

def cachedGroupNext (T : ThinNetwork) (C : ThinCache) (gi u : Nat) : List Nat :=
  if u==sp T then (groupRoots T gi).flatMap (fun root=>thinCachedNext T C root (sp T))
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (thinCachedBase T C u).map Prod.snd

theorem cachedGroupNext_eq (T : ThinNetwork) (gi : Nat) : cachedGroupNext T (thinBaseCache T) gi=groupNext T gi := by
  funext u
  unfold cachedGroupNext groupNext
  by_cases he:u=sp T
  · simp only [he,beq_self_eq_true,if_true,thinCachedNext_eq]
    congr 1
    funext root
    simp [nextThin,quick_root_eq,rootFirst]
  · simp only [he,beq_iff_eq,if_false,thinCachedBase_eq,quick_base_eq]
end HyperbolicBugma.GlobalTransport.Thin
