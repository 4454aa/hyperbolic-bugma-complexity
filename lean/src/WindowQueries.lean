import TransportAudit
import LocalWindows
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

/-- Addresses consumed by the finite empty-transport rule: the player frame,
its four adjacent positions, the adjacency around each possible target,
and all side-sweep contacts. Missing addresses are retained. -/
def queries (T : Atlas) (u : Nat) : List Vec :=
  let p:=u/4; let h:=u%4; let r:=T.rows[p]!
  [r.center]++r.adjacent++(r.links.flatMap fun q=>match q with
    | none=>[]
    | some i=>T.rows[i]!.adjacent)++
    ([1,3].flatMap fun d=>events1.map fun e=>baseTransform r ((h+d)%4) h e.center)

def firstQuery (x : Vec) : Prop := nonpos (forward seam0.v x) ∨ middleZone x
def middleQuery (x : Vec) : Prop := middleZone x ∨ middleZone (shift inverse x)
def lastQuery (x : Vec) : Prop := middleZone (shift inverse x) ∨ lastZone (shift inverse x)
instance (x : Vec) : Decidable (firstQuery x) := by unfold firstQuery; infer_instance
instance (x : Vec) : Decidable (middleQuery x) := by unfold middleQuery; infer_instance
instance (x : Vec) : Decidable (lastQuery x) := by unfold lastQuery; infer_instance

def windowQuery (group : List Nat) (x : Vec) : Bool :=
  if group.foldl min 32 / 8=0 then decide (firstQuery x)
  else if group.foldl max 0 / 8=3 then decide (lastQuery x)
  else decide (middleQuery x)

def allWindowQueries (T : Network) (owner : Array (Option Nat)) : Bool :=
  (List.range owner.size).all fun i=>match owner[i]! with
    | none=>true
    | some g=> (queries T.atlas i).all (windowQuery groups[g]!)

theorem first_query_membership {x : Vec} (h : firstQuery x) (n n' : Nat) :
    x∈periodicMap n ↔ x∈periodicMap n' := first_window h

theorem middle_query_membership {x : Vec} (h : middleQuery x) {n n' j j' : Nat}
    (hj : j+1≤n-3) (hj' : j'+1≤n'-3) :
    iterate frame j x∈periodicMap n ↔ iterate frame j' x∈periodicMap n' := by
  apply middle_window hj hj'
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr ⟨shift inverse x,h,(shift_inverse_r x).symm⟩

theorem last_query_membership {x : Vec} (h : lastQuery x) (n n' : Nat) :
    iterate frame (n-3) (shift inverse x)∈periodicMap n ↔
    iterate frame (n'-3) (shift inverse x)∈periodicMap n' := last_window h

/-- Extract the individual exact membership premise from a successful
finite geometric query audit. -/
theorem query_window_of_checked {T : Network} {owner : Array (Option Nat)}
    (h : allWindowQueries T owner=true) {i g : Nat} (hi : i<owner.size)
    (hg : owner[i]! = some g) {x : Vec} (hx : x∈queries T.atlas i) : windowQuery groups[g]! x=true := by
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hg] at hh
  exact List.all_eq_true.mp hh x hx

end HyperbolicBugma.GlobalTransport
