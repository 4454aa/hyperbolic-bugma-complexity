import CrossingTheorems
import InputSemantics

namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.Physical
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.LockCheck
open HyperbolicBugma.CrossingTransport (turnFrame tail poseFor sentinel sentinelHeart)
open HyperbolicBugma.FirstReturn (Vertex Label generate closed parents checkRoot lookup parent_witness walk_bound lookup_mem)
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def core : List Frame := ((lockRows.toList.zipIdx.filter (fun (_,i) => i != 231 && i != 232)).map (fun (r,_) => frameOf r))
def portFrames : List Frame := cuts.toList.map (fun c => turnFrame (frameOf lockRows[c.p]!) c.h)
def tails : List (List Frame) := portFrames.map tail
def cells : List Frame := tails.foldl unionFrames core
def outerCuts : List Frame := tails.map (fun fs => fs[16]!)
def longRows : Array Row := rowsOf (unionFrames cells [sentinel,sentinelHeart])
def contacts (rows : Array Row) (es : List CanonicalEvent) (p port h : Nat) : List Event :=
  let cs : List Contact := es.map fun e =>
    let c := baseTransform rows[p]! port h e.center
    ⟨e,c,centerIndex rows c⟩
  cs.map fun c =>
    let ip : Option Nat := do
      let i ← c.cell
      if c.e.start || c.e.rankEnd≤c.e.rank then none else
      let prev := cs.filter (fun x => x.e.rankEnd == c.e.rank && x.e.rankEnd>x.e.rank && x.center != c.center)
      match prev with
      | [v] => pure (((rows[i]!.adjacent.findIdx? (fun r => r==v.center)).getD 0+2)%4)
      | _ => none
    ⟨c.cell,ip,c.e.rank,c.e.rankEnd⟩

def longSweeps : Array (Option (List Event)) := Id.run do
  let rows := longRows
  let e1 := canonical 1 touched1
  let e2 := canonical 2 touched2
  let mut table := Array.replicate (rows.size*4*4*2) none
  for p in [:rows.size] do
    for h in [:4] do
      for d in [1,3] do
        let port := (h+d)%4
        if rows[p]!.links[port]!.isSome then
          table := table.set! (((p*4+port)*4+h)*2) (some (contacts rows e1 p port h))
          table := table.set! (((p*4+port)*4+h)*2+1) (some (contacts rows e2 p port h))
  return table

def longGeometry : Geometry :=
  let rows := longRows
  let table := longSweeps
  ⟨rows, fun p d h k => if k=0 || k>2 then none else table[((p*4+d)*4+h)*2+k-1]?.join⟩

def cutPoses : List (Nat×Nat) := outerCuts.filterMap (poseFor longGeometry)
def cutIndexLong (s : State) : Option Nat := cutPoses.findIdx? (fun (p,_) => p==s.player)
def isCut (s : State) : Bool := (cutIndexLong s).isSome
def beyond (s : State) : Bool := tails.any (fun fs => fs.drop 17 |>.any (fun f => f.c0==longRows[s.player]!.center))

structure Stock where
  b : Nat
  t : Nat
  entities : List (Nat×Nat×Nat)
  deriving DecidableEq, Repr, Inhabited

def residual (s : State) (p v n : Nat) : List (Nat×Nat×Nat) :=
  ((List.range n).filter (fun q => q != p && q != v && s.cells[q]!.id != 0)).map (fun q =>
    (q,s.cells[q]!.id,s.cells[q]!.h))

def oldStock (r : Seed) : Stock := ⟨r.b,r.t,(residual r.state r.state.player cuts[r.atPort]!.v 257).filter (fun (q,_,_) => q != 231 && q != 232)⟩
def inventory : List Stock := ((seeds.filter (fun r => r.atPort==0)).map oldStock)
def cleanInventory : List Stock := ((clean.filter (fun r => r.atPort==0)).map oldStock)

def rootState (r : Stock) (i : Nat) (rev : Bool) : Option State := do
  let (p,h0) := cutPoses[i]!
  let h := (h0+if rev then 2 else 0)%4
  let (v,vh) ← step longGeometry p h
  let (e,eh) ← poseFor longGeometry sentinel
  let (a,ah) ← step longGeometry e eh
  let s : State := ⟨Array.replicate longRows.size default,p,0⟩
  let s := r.entities.foldl (fun s (q,id,hh) => write s q id hh) s
  return write (write (write (write s p 1 h) v 103 vh) e 11 eh) a 101 ah

def returnedStock (r : Stock) (i j : Nat) (s : State) : Option Stock := do
  let h := s.cells[s.player]!.h
  let (v,vh) ← step longGeometry s.player h
  if h%2 != cutPoses[j]!.2%2 || scan longGeometry s s.player != [(v,vh,103)] then none
  else
    let (e,eh) ← poseFor longGeometry sentinel
    let (a,ah) ← step longGeometry e eh
    if s.cells[e]! != ⟨11,eh⟩ || s.cells[a]! != ⟨101,ah⟩ then none
    else
      let stock := residual s s.player v cells.length
      if !stock.all (fun (q,id,_) => q<255 && heart id) || stock.length != 11 then none
      else if i==j then some ⟨r.b,r.t,stock⟩
      else if j != (i ^^^ 2) || i/2 != (if i%2=0 then r.b else r.t) || (i%2=1 && r.b != 1) then none
      else some ⟨if i%2=0 then 1-r.b else r.b,if i%2=1 then 1-r.t else r.t,stock⟩

def terminalOK (r : Stock) (i : Nat) (a : Label) : Bool :=
  match a.vertex with
  | none => true
  | some s =>
    !beyond s && match cutIndexLong s with
      | none => true
      | some j => match returnedStock r i j s with
        | none => false
        | some ret => inventory.any (fun k => decide (k=ret))

def cleanWitness (r : Stock) (i : Nat) (a : Label) : Bool :=
  match a.vertex with
  | none => false
  | some s =>
    match cutIndexLong s with
    | none => false
    | some j =>
      j != i && s.cells[s.player]!.h==cutPoses[j]!.2 &&
        match returnedStock r i j s with
        | none => false
        | some ret => cleanInventory.any (fun k => decide (k=ret))

def legal (r : Stock) (i : Nat) : Bool :=
  i/2 == (if i%2=0 then r.b else r.t) && (i%2=0 || r.b==1)

def auditOne (r : Stock) (i : Nat) (rev : Bool) : Except String (Nat×Bool) := do
  let some root := rootState r i rev | throw "bad root"
  let out := CrossingTheorems.next longGeometry root rev isCut
  let ls ← generate out
  if !checkRoot ls || !closed out ls || !parents out ls then throw "bad BFS certificate"
  if !ls.all (terminalOK r i) then throw "invalid return or region escape"
  let wit := ls.any (cleanWitness r i)
  if !rev && cleanInventory.any (fun k => decide (k=r)) && legal r i && !wit then throw "clean crossing missing"
  return (ls.length,wit)


def auditOK (r : Stock) (i : Nat) (rev : Bool) : Bool :=
  match rootState r i rev with
  | none => false
  | some root =>
    let out := CrossingTheorems.next longGeometry root rev isCut
    match generate out with
    | .error _ => false
    | .ok ls => checkRoot ls && closed out ls && parents out ls &&
      ls.all (terminalOK r i) &&
      (rev || !(cleanInventory.any (fun k => decide (k=r))) || !legal r i ||
        ls.any (cleanWitness r i))

def allAudit : Bool :=
  inventory.all (fun r => (List.range 4).all (fun i => auditOK r i false && auditOK r i true))

theorem geometry_valid : checkGeometry longRows=true := by native_decide
theorem core_count : core.length=255 := by native_decide
theorem opened_count : cells.length=343 := by native_decide
theorem inventory_count : inventory.length=16 := by native_decide



end HyperbolicBugma.LongLock
