import WindowQueries
import PeriodicAtlas
import TransportProof
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic

/-- Use the periodic atlas itself as the reference, not the arbitrary BFS
frames. In particular a two-quarter-turn difference at an interior cell is
already reflected in its pose number. -/
def periodicReference : Option Network := buildNetwork (periodicAtlas 4)

/-- The check is intentionally per root, and validates all present labels,
not just a closure's selected optimum path. All actual local queries at
nonterminal poses are retained, including the initially special root. -/
def rootWindowAt (T : Network) (root : Nat) (group : List Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u == win T then group.contains 5
  else
    let p := if u==special T then T.ports[root]!/4 else u/4
    let code := if u==special T then T.ports[root]! else u
    if u != special T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>group.contains (j/2)
    else zoneOK T group p && (queries T.atlas code).all (windowQuery group)

def rootWindowOK (T : Network) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=> check ls (special T) (next T root) &&
    (ls.size==special T+2) && (List.range ls.size).all (rootWindowAt T root groups[gi]! ls)

def checkReference (T : Network) : Bool :=
  (List.range 64).all fun root =>
    let ls := table T root
    rootWindowOK T root ls && sameTrip (result T root ls) (expected.filter (fun t=>t.src==root))

def periodicReferenceChecked : Bool := match periodicReference with
  | none=>false
  | some T=>checkReference T

theorem root_window_test {T : Network} {root : Nat} (h : checkReference T=true) (hr : root<64) :
    rootWindowOK T root (table T root)=true ∧
      sameTrip (result T root (table T root)) (expected.filter (fun t=>t.src==root))=true := by
  have hh := List.all_eq_true.mp h root (List.mem_range.mpr hr)
  simpa only [Bool.and_eq_true] using hh

theorem root_window_group {T : Network} {root : Nat} {ls : Table}
    (h : rootWindowOK T root ls=true) : ∃ gi, ownerGroup root=some gi ∧
      check ls (special T) (next T root)=true ∧ ls.size=special T+2 ∧
      ∀ u<ls.size, rootWindowAt T root groups[gi]! ls u=true := by
  unfold rootWindowOK at h
  cases hg : ownerGroup root with
  | none=>simp [hg] at h
  | some gi=>
    simp only [hg,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨gi,rfl,h.1.1,h.1.2,?_⟩
    intro u hu
    exact List.all_eq_true.mp h.2 u (List.mem_range.mpr hu)

end HyperbolicBugma.GlobalTransport
