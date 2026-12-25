import PeriodicReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic

/-- Cache the costly exact algebraic neighborhood query only once per
pose. The root-dependent cut and terminal tests remain unmodified. -/
def queryCache (T : Network) : Array (List HyperbolicBugma.Physical.Vec) :=
  (Array.range (special T)).map (queries T.atlas)
def cachedQuery (T : Network) (C : Array (List HyperbolicBugma.Physical.Vec)) (u : Nat) :=
  if u<C.size then C[u]! else queries T.atlas u

theorem cachedQuery_eq (T : Network) (u : Nat) : cachedQuery T (queryCache T) u=queries T.atlas u := by
  unfold cachedQuery queryCache
  split
  · rename_i hu
    rw [getElem!_pos ((Array.range (special T)).map (queries T.atlas)) u hu,Array.getElem_map,Array.getElem_range]
  · rfl

def cachedRootWindowAt (T : Network) (C : Array (List HyperbolicBugma.Physical.Vec))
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
    else zoneOK T group p && (cachedQuery T C code).all (windowQuery group)

theorem cachedRootWindowAt_eq (T : Network) (root : Nat) (g : List Nat) (ls : Table) (u : Nat) :
    cachedRootWindowAt T (queryCache T) root g ls u=rootWindowAt T root g ls u := by
  unfold cachedRootWindowAt rootWindowAt
  simp only [cachedQuery_eq] <;> rfl

def cachedRootWindowOK (T : Network) (C : Array (List HyperbolicBugma.Physical.Vec)) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=> check ls (special T) (next T root) &&
    (ls.size==special T+2) && (List.range ls.size).all (cachedRootWindowAt T C root groups[gi]! ls)

theorem cachedRootWindowOK_eq (T : Network) (root : Nat) (ls : Table) :
    cachedRootWindowOK T (queryCache T) root ls=rootWindowOK T root ls := by
  unfold cachedRootWindowOK rootWindowOK
  simp only [show ∀ gi, cachedRootWindowAt T (queryCache T) root groups[gi]! ls=rootWindowAt T root groups[gi]! ls from
    fun _=>funext (cachedRootWindowAt_eq T root _ ls)] <;> rfl

def cachedCheckReference (T : Network) : Bool :=
  let C:=queryCache T
  (List.range 64).all fun root=>
    let ls:=table T root
    cachedRootWindowOK T C root ls && sameTrip (result T root ls) (expected.filter (fun t=>t.src==root))

theorem cachedCheckReference_eq (T : Network) : cachedCheckReference T=checkReference T := by
  unfold cachedCheckReference checkReference
  simp only [cachedRootWindowOK_eq] <;> rfl

def cachedPeriodicReferenceChecked : Bool := match periodicReference with
  | none=>false
  | some T=>cachedCheckReference T

theorem cachedPeriodicReference_eq : cachedPeriodicReferenceChecked=periodicReferenceChecked := by
  unfold cachedPeriodicReferenceChecked periodicReferenceChecked
  cases periodicReference <;> simp [cachedCheckReference_eq]

end HyperbolicBugma.GlobalTransport
