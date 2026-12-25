import FastReferenceCheck
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- An overapproximate union reachability cache is an optimization only:
missing entries always fall back to the original exact query. The
equivalence therefore does not require claiming the cache complete. -/
def sparseReachBool (N root : Nat) (next : Nat→List Nat) : Array Bool := Id.run do
  let mut seen:=Array.replicate N false
  let mut queue:=#[root]
  seen:=seen.set! root true
  for i in [:N] do
    if i≥queue.size then break
    for q in next queue[i]! do
      if q<N && !seen[q]! then
        seen:=seen.set! q true
        queue:=queue.push q
  return seen

def cacheUnionNext (T : Network) (u : Nat) : List Nat :=
  if u==special T then (List.range T.ports.size).flatMap (fun r=>next T r u)
  else if u≥special T || T.cut[u/4]!.isSome then []
  else T.base[u]!.map Prod.snd

def sparseQueryCache (T : Network) : Array (Option (List Vec)) :=
  let seen:=sparseReachBool (special T+2) (special T) (cacheUnionNext T)
  (Array.range (special T)).map (fun u=>
    if seen[u]! || T.ports.contains u then some (queries T.atlas u) else none)

def sparseCachedQuery (T : Network) (C : Array (Option (List Vec))) (u : Nat) : List Vec :=
  if u<C.size then
    match C[u]! with
    | some qs=>qs
    | none=>queries T.atlas u
  else queries T.atlas u

theorem sparseCachedQuery_eq (T : Network) (u : Nat) :
    sparseCachedQuery T (sparseQueryCache T) u=queries T.atlas u := by
  unfold sparseCachedQuery sparseQueryCache
  dsimp only
  split
  · rename_i hu
    rw [getElem!_pos _ u hu,Array.getElem_map,Array.getElem_range]
    split
    · rename_i qs heq
      split at heq <;> simp_all
    · rfl
  · rfl

def sparseRootWindowAt (T : Network) (C : Array (Option (List Vec)))
    (root : Nat) (group : List Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u == win T then group.contains 5
  else
    let p := if u==special T then T.ports[root]!/4 else u/4
    let code := if u==special T then T.ports[root]! else u
    if u != special T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>group.contains (j/2)
    else zoneOK T group p && (sparseCachedQuery T C code).all (windowQuery group)

theorem sparseRootWindowAt_eq (T : Network) (root : Nat) (g : List Nat) (ls : Table) (u : Nat) :
    sparseRootWindowAt T (sparseQueryCache T) root g ls u=rootWindowAt T root g ls u := by
  unfold sparseRootWindowAt rootWindowAt
  simp only [sparseCachedQuery_eq] <;> rfl

def sparseRootWindowOK (T : Network) (C : Array (Option (List Vec))) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=>check ls (special T) (next T root) &&
    (ls.size==special T+2) && (List.range ls.size).all (sparseRootWindowAt T C root groups[gi]! ls)

theorem sparseRootWindowOK_eq (T : Network) (root : Nat) (ls : Table) :
    sparseRootWindowOK T (sparseQueryCache T) root ls=rootWindowOK T root ls := by
  unfold sparseRootWindowOK rootWindowOK
  simp only [show ∀ gi,sparseRootWindowAt T (sparseQueryCache T) root groups[gi]! ls=rootWindowAt T root groups[gi]! ls from
    fun _=>funext (sparseRootWindowAt_eq T root _ ls)] <;> rfl

def sparseCheckReference (T : Network) : Bool :=
  let C:=sparseQueryCache T
  (List.range 64).all fun root=>
    let ls:=table T root
    sparseRootWindowOK T C root ls && sameTrip (result T root ls) (expected.filter (fun t=>t.src==root))

theorem sparseCheckReference_eq (T : Network) : sparseCheckReference T=checkReference T := by
  unfold sparseCheckReference checkReference
  simp only [sparseRootWindowOK_eq] <;> rfl

def sparsePeriodicReferenceChecked : Bool :=
  match quickPeriodicReference with
  | none=>false
  | some T=>sparseCheckReference T

theorem sparsePeriodicReference_eq : sparsePeriodicReferenceChecked=periodicReferenceChecked := by
  unfold sparsePeriodicReferenceChecked periodicReferenceChecked
  rw [quickPeriodicReference_eq]
  cases periodicReference <;> simp [sparseCheckReference_eq]

end HyperbolicBugma.GlobalTransport.Thin
