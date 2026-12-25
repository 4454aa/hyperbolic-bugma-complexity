import FullRules
import RoomTransport

/-! The geometry callback uses the exact algebraic contact code from
RoomSweep. Short templates are regenerated with a fixed finite budget.
Long templates admit at most one expansion for each touched open centre;
walls are tested but never expanded. This mirrors the original finiteSweep.
All rank comparisons use only arithmetic in Z[phi] and exact radical signs. -/
namespace HyperbolicBugma.FullGeometry
open HyperbolicBugma
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullState
open HyperbolicBugma.FullRules (Geometry Event)

def northStart (k : Nat) : Frame :=
  (List.range k).foldl (fun f _ => nextFrame f 0) origin

def neighborsFrames (f : Frame) : List Frame := (List.range 4).map (nextFrame f)

structure SweepWork where
  queue : List Frame
  seen : List Vec
  items : List (Vec × Root × Root)
  deriving Inhabited

/-- Long sweeps use the same contact-before-expand rule as finiteSweep.
The candidate budget is independent of the extent of the hyperbolic disk. -/
def sweepLoop (k : Nat) (mayExpand : Vec → Bool) : Nat → SweepWork → SweepWork
  | 0,w => w
  | fuel+1,w =>
    match w.queue with
    | [] => w
    | f::fs =>
      if w.seen.contains f.c0 then sweepLoop k mayExpand fuel {w with queue:=fs}
      else
        let hits := exactContact f k
        let expand := !hits.isEmpty && mayExpand f.c0
        let w' : SweepWork := ⟨fs++(if expand then neighborsFrames f else []),
          f.c0::w.seen, w.items++hits.map (fun (a,b) => (f.c0,a,b))⟩
        sweepLoop k mayExpand fuel w'

def sweepWork (k budget : Nat) (mayExpand : Vec → Bool) : SweepWork :=
  sweepLoop k mayExpand budget ⟨[northStart k],[],[]⟩

def shortWork (k : Nat) : SweepWork := sweepWork k 50000 (fun _ => true)
def shortComplete (k : Nat) : Bool := (shortWork k).queue.isEmpty

theorem shortTemplates_complete : [1,2,3,4,5].all shortComplete=true := by native_decide

def shortEvents (k : Nat) : List CanonicalEvent := ranked (shortWork k).items

def eqEventList (a b : List CanonicalEvent) : Bool := sameEvents a b
theorem short1_correct : eqEventList (shortEvents 1) events1=true := by native_decide
theorem short2_correct : eqEventList (shortEvents 2) events2=true := by native_decide

/-- Full canonical affine Lorentz map. Its inverse expresses global frame
vectors in the sweep's canonical coordinates. -/
def base (F : Frame) (d h : Facing) : Frame :=
  let r := getRow [] 0 F
  ⟨baseTransform r d.val h.val unitK,baseTransform r d.val h.val unitX,
    baseTransform r d.val h.val unitY⟩

def findIndex {n : Nat} (fs : Vector Frame n) (c : Vec) : Option (Fin n) :=
  (List.finRange n).find? (fun i => fs[i].c0==c)

def stepOf {n : Nat} (fs : Vector Frame n) (p : Fin n) (d : Facing) : Option (Fin n × Facing) := do
  let q ← findIndex fs (nextFrame fs[p] d.val).c0
  let back ← (neighborsOf fs[q]).findIdx? (fun c => c==fs[p].c0)
  return (q,face (back+2))

def longWork {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) : SweepWork :=
  sweepWork k (4*n+1) (fun c => (findIndex fs (shift F c)).isSome)

structure GlobalContact (n : Nat) where
  e : CanonicalEvent
  globalCenter : Vec
  cell : Option (Fin n)

def sortedEvents {n : Nat} (fs : Vector Frame n) (F : Frame) (es : List CanonicalEvent) : List (Event n) :=
  let cs : List (GlobalContact n) := es.map fun e =>
    let c := shift F e.center
    ⟨e,c,findIndex fs c⟩
  let out := cs.map fun t =>
    let ep := t.e
    let op : Option Facing := do
      let q ← t.cell
      if ep.start || ep.rankEnd≤ep.rank then none else
      let prev := cs.filter (fun x => x.e.rankEnd==ep.rank && x.e.rankEnd>x.e.rank && x.globalCenter != t.globalCenter)
      match prev with
      | [p] =>
        let back ← (neighborsOf fs[q]).findIdx? (fun c => c==p.globalCenter)
        return face (back+2)
      | _ => none
    (⟨t.cell,op,ep.rank,ep.rankEnd⟩ : Event n)
  out.mergeSort (fun a b=>a.rank≤b.rank)

def exactSweep {n : Nat} (fs : Vector Frame n) (p : Fin n) (d h : Facing) (k : Nat) :
    List (Event n) :=
  let F := base fs[p] d h
  let es := if k≤5 then shortEvents k else ranked (longWork fs F k).items
  sortedEvents fs F es

def build {n : Nat} (fs : Vector Frame n) (floor : Fin n → Option (Fin 7)) : Geometry n :=
  ⟨stepOf fs,exactSweep fs,floor⟩

/- Address resolver from the original exact greedy algorithm. Fuel prevents
invalid addresses (and misconfigured inputs) from creating unbounded storage.
For valid addresses a separate geometric descent lemma is needed to give a
uniform polynomial choice of fuel. -/
def nextCloser (target : Vec) (F : Frame) : Option Frame := Id.run do
  let mut best := dot F.c0 target
  let mut result : Option Frame := none
  for d in [:4] do
    let q := nextFrame F d
    let v := dot q.c0 target
    if sign (v.sub best)<0 then
      best := v
      result := some q
  return result

def resolveAux (target : Vec) : Nat → Frame → Option Frame
  | 0,f => if f.c0==target then some f else none
  | fuel+1,f => if f.c0==target then some f else do
    let q ← nextCloser target f
    resolveAux target fuel q

def resolve (target : Vec) (fuel : Nat) : Option Frame :=
  if !target.k.positive || dot target target != Phi.one then none else resolveAux target fuel origin

theorem resolveAux_result {target : Vec} {fuel : Nat} {f q : Frame}
    (h : resolveAux target fuel f=some q) : q.c0=target := by
  induction fuel generalizing f q with
  | zero =>
    simp [resolveAux] at h
    exact h.2.symm ▸ h.1
  | succ k ih =>
    simp [resolveAux] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst q
      exact he
    · cases hn : nextCloser target f with
      | none => simp [hn] at h
      | some r =>
        simp [hn] at h
        exact ih h

theorem resolve_result {target : Vec} {fuel : Nat} {q : Frame}
    (h : resolve target fuel=some q) : q.c0=target := by
  unfold resolve at h
  split at h
  · contradiction
  · exact resolveAux_result h

end HyperbolicBugma.FullGeometry
