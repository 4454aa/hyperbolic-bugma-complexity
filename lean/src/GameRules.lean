import LocalGeometry

/-! Executable pure rules for the red/blue-heart lock test environment.
Only enemy 21 (and enemy 11 for the final attack) are supported here.
No animation, engine caches, or numeric sweeping approximation. Geometry and
ordered contact tables are explicit inputs to be independently certified. -/
namespace HyperbolicBugma.Game
open HyperbolicBugma.LocalGeometry

structure Entity where
  id : Nat := 0
  h : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure State where
  cells : Array Entity
  player : Nat
  status : Nat := 0 -- 0 running, 1 won, 2 dead
  deriving DecidableEq, Repr, Inhabited

structure Event where
  cell : Option Nat
  port : Option Nat
  rank : Nat
  rankEnd : Nat
  deriving DecidableEq, Repr, Inhabited

structure Geometry where
  rows : Array Row
  sweep : Nat → Nat → Nat → Nat → Option (List Event)

def heart (id : Nat) : Bool := id == 131 || (101 ≤ id && id ≤ 103) || (111 ≤ id && id ≤ 113) || (121 ≤ id && id ≤ 123)
def enemy (id : Nat) : Bool := id == 11 || id == 21

def step (g : Geometry) (p d : Nat) : Option (Nat × Nat) := do
  let r ← g.rows[p]?
  let q ← r.links[d]!
  pure (q,(d+r.orient[d]!)%4)

def rayAux (g : Geometry) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel+1, p, h => match step g p h with
    | none => []
    | some (q,h') => (q,h') :: rayAux g fuel q h'

def ray (g : Geometry) (p h : Nat) : List (Nat × Nat) := rayAux g g.rows.size p h

def write (s : State) (p id h : Nat) : State :=
  {s with cells := s.cells.set! p ⟨id, if id=0 then 0 else h⟩}
def clear (s : State) (p : Nat) : State := write s p 0 0

def scanAux (s : State) : List (Nat×Nat) → Option Nat → List (Nat×Nat×Nat)
  | [], _ => []
  | (q,h)::xs, color =>
    let a := s.cells[q]!
    if !(heart a.id) || a.h  !=  h || (color.isSome && color  !=  some (a.id/10)) then []
    else (q,h,a.id) :: if a.id==131 || a.id%10==3 then scanAux s xs (some (a.id/10)) else []

def scan (g : Geometry) (s : State) (p : Nat) : List (Nat×Nat×Nat) :=
  let a := s.cells[p]!
  if a.id==1 || enemy a.id then scanAux s (ray g p a.h) none else []

def damage (g : Geometry) (s : State) (p : Nat) : State :=
  let xs := scan g s p
  match xs.head?, xs.getLast? with
  | some (_,_,first), some (q,h,id) =>
    if first==131 then s
    else if id%10>1 then write s q (id-1) h
    else let t := clear s q
         if xs.length==1 then
           let t := clear t p
           if p==s.player then {t with status := 2} else t
         else t
  | _, _ => s

def finish (g : Geometry) (s : State) : State := Id.run do
  let mut t := s
  let mut live := 0
  for q in [:s.cells.size] do
    if enemy t.cells[q]!.id then
      if (scan g t q).isEmpty then t := clear t q else live := live+1
  if t.cells[t.player]!.id  !=  1 then return {t with status := 2}
  if (scan g t t.player).isEmpty then return {clear t t.player with status := 2}
  if live==0 then return {t with status := 1}
  return t

/-- Straight push plan, obtained without mutating the board. -/
def pushPlanAux (g : Geometry) (s : State) (protect : Option Nat) : Nat → Nat → Nat → Option (List (Nat×Nat×Nat))
  | 0, _, _ => none
  | fuel+1, q, d =>
    let a := s.cells[q]!
    if a.id==0 then some []
    else if heart a.id && protect  !=  some q then do
      let (r,hd) ← step g q d
      let rest ← pushPlanAux g s protect fuel r hd
      pure ((q,r,(a.h+hd+4-d)%4)::rest)
    else none

def pushPlan (g : Geometry) (s : State) (q d : Nat) (protect : Option Nat := none) : Option (List (Nat×Nat×Nat)) :=
  pushPlanAux g s protect (g.rows.size+1) q d

def commitPush (s : State) (moves : List (Nat×Nat×Nat)) : State :=
  moves.reverse.foldl (fun t (a,b,h) => clear (write t b t.cells[a]!.id h) a) s

def eventGroups (es : List Event) : List (List Event) :=
  let groups := es.foldl (fun (gs : List (List Event)) x =>
    match gs with
    | [] => [[x]]
    | []::rest => [x]::rest
    | (a::as)::rest => if a.rank == x.rank then (x::a::as)::rest else [x]::gs) []
  groups.reverse.map List.reverse

/-- Resolve all simultaneous contacts on the same board. Separate pushes are
planned independently, and conflicting write sets are rejected. -/
def groupPush (g : Geometry) (s : State) (group : List Event) (protectedCell : Nat) : Option (State × List Nat) := Id.run do
  let mut planned : List (Nat×Nat×Nat) := []
  let mut touched : List Nat := []
  let mut moved : List Nat := []
  for ev in group do
    if ev.cell==some protectedCell then continue
    let some q := ev.cell | return none
    let id := s.cells[q]!.id
    if id==0 then continue
    if !(heart id) then return none
    let some port := ev.port | return none
    let some moves := pushPlan g s q port (some protectedCell) | return none
    let cells := moves.flatMap (fun (a,b,_) => [a,b])
    if cells.any (fun q => touched.contains q) then return none
    touched := touched ++ cells
    moved := moved ++ moves.map Prod.fst
    planned := planned ++ moves.reverse
  -- All pushes of the same event group were computed on the pre-group board.
  let mut t := s
  for (a,b,h) in planned do
    t := clear (write t b t.cells[a]!.id h) a
  return some (t,moved)

def sweepApply (g : Geometry) (s : State) (a b : Nat) (events : List Event) : Option (State × List Nat) := Id.run do
  let mut t := s
  let mut moved : List Nat := []
  let mut active : List Event := []
  for group in eventGroups events do
    let some first := group.head? | continue
    let some (s',pushed) := groupPush g t group a | return none
    t := s'
    moved := moved ++ pushed
    active := (active.filter (fun ev => ev.rankEnd ≥ first.rank)) ++ group
    if active.any (fun ev => match ev.cell with
      | none => false
      | some q => q  !=  a && t.cells[q]!.id  !=  0) then return none
  if t.cells[b]!.id  !=  0 then return none
  return some (t,moved)

/-- `Except.error` indicates the requested geometric table or supported rule
is absent, not an illegal move. A future closure certificate must reject every
such error. `none` is an illegal direction input. -/
def transition (g : Geometry) (old : State) (d : Nat) : Except String (Option State) := do
  if old.status != 0 || d≥4 then return none
  let p := old.player
  let h := old.cells[p]!.h
  let port := (h+d)%4
  let some (q,transported) := step g p port | return none
  let mut s := old
  let stack := scan g old p
  if heart s.cells[q]!.id then
    let some moves := pushPlan g s q transported | return none
    s := commitPush s moves
  if enemy s.cells[q]!.id then
    let id := s.cells[q]!.id
    s := damage g s q
    if id==11 then s := damage g s p
  else if s.cells[q]!.id==0 then
    let nh := (transported+4-d)%4
    s := {write (clear s p) q 1 nh with player := q}
    if d != 0 then
      let targets := ray g q nh
      let mut displaced : List Nat := []
      for k in [:stack.length] do
        let (a,ah,id) := stack[k]!
        let some (b,bh) := targets[k]? | break
        if displaced.contains a || s.cells[a]!.id != id || s.cells[a]!.h != ah then break
        let events ← if d==2 then
          let od := (ah+2)%4
          let some (_,hd) := step g a od | throw "axial target missing"
          pure [⟨some a,none,0,0⟩,⟨some b,some hd,1,1⟩]
        else
          match g.sweep p port h (k+1) with
          | none => throw "sweep table missing"
          | some es => pure es
        let some (trial,pushed) := sweepApply g s a b events | break
        displaced := displaced ++ pushed
        s := clear (write trial b id bh) a
        if k+1<stack.length && (scan g s s.player).length<k+1 then break
  else return none
  return some (finish g s)

end HyperbolicBugma.Game
