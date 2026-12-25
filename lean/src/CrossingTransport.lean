import RoomTransport

/-! Four long-tailed crossing arms. The finite crossing is constructed by
exact frame arithmetic and each explored move is independently evaluated by
Game.transition. -/
namespace HyperbolicBugma.CrossingTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport

def turnFrame (F : Frame) (h : Nat) : Frame :=
  ⟨F.c0, shift F (rotate h unitX), shift F (rotate h unitY)⟩

/-- The frame carried here has its north axis equal to the player's heading. -/
def footprintAt (F : Frame) (d : Nat) : List Frame :=
  let T := nextFrame F d
  let a := nextFrame F 0
  let b := nextFrame T 0
  let extra := if d%2=1 then
    let cs := (canonical 1 touched1).map fun e =>
      baseTransform (getRow [] 0 F) d 0 e.center
    (ball F 3).filter (fun f => cs.any (fun c => decide (f.c0=c)))
    else []
  unionFrames [F,a,T,b] extra

def lay (F : Frame) (w : List Nat) (openCells : List Frame) : Frame × List Frame :=
  w.foldl (fun (s,fs) d => (nextFrame s d,unionFrames fs (footprintAt s d))) (F,openCells)

def words : List (List Nat) := [[2,3,2],[2,1,2],[0,3,2,2],[0,3,2,2]]

def crossingCore : List Frame × List Frame := Id.run do
  let mut cells := [origin]
  let mut ports : List Frame := []
  for i in [:4] do
    let f := turnFrame origin ((i+if i<2 then 2 else 0)%4)
    let (f',cs) := lay f (List.replicate 5 (if i<2 then 2 else 0) ++ words[i]! ++ [2,0]) cells
    cells := cs
    ports := ports ++ [f']
  return (cells,ports)

def tail (F : Frame) : List Frame :=
  (List.range 24).foldl (fun fs _ => fs ++ [nextFrame fs.getLast! 2]) [F]

def tails : List (List Frame) := crossingCore.2.map tail

def crossingCells : List Frame :=
  tails.foldl unionFrames crossingCore.1

def cutFrames : List Frame := tails.map (fun fs => fs[16]!)

/-- Keep the global target isolated, as in original outer-cut test. -/
def sentinel : Frame := (List.range 100).foldl (fun f _ => nextFrame f 0) origin

def sentinelHeart : Frame := nextFrame sentinel 0

def crossingGeometry : Geometry :=
  let rows := rowsOf (unionFrames crossingCells [sentinel,sentinelHeart])
  ⟨rows,fun p d h k => if k=1 then some (eventsAt rows p d h) else none⟩

def poseFor (g : Geometry) (F : Frame) : Option (Nat × Nat) := do
  let p ← centerIndex g.rows F.c0
  let h ← g.rows[p]!.adjacent.findIdx? (fun c => c==(nextFrame F 0).c0)
  pure (p,h)

def mkState (g : Geometry) (p h : Nat) : Option State := do
  let (a,ah) ← step g p h
  let (r,rh) ← poseFor g sentinel
  let (v,vh) ← step g r rh
  let s : State := ⟨Array.replicate g.rows.size default,p,0⟩
  pure (write (write (write (write s p 1 h) a 103 ah) r 11 rh) v 101 vh)

def checkLive (g : Geometry) (s : State) (p h : Nat) : Bool := match mkState g p h with
  | none => false
  | some t => decide (s = t)

/-- Do not identify the distinguished root with a first return to the same
pose, since that first return is a valid terminal. All nonterminal states
are visited once. The BFS bound is independently checked against exhaustion. -/
structure Stats where
  processed : Nat := 0
  actions : Nat := 0
  returns : Nat := 0
  crossings : Nat := 0
  normalWitness : Bool := false
  deriving DecidableEq, Repr, Inhabited

def normalCutPoses : List (Nat×Nat) := cutFrames.filterMap (poseFor crossingGeometry)

def checkRoot (i r : Nat) : Except String Stats := do
  let g := crossingGeometry
  let (p,h0) := normalCutPoses[i]!
  let h := (h0+r)%4
  let some start := mkState g p h | throw "bad root"
  let mut queue : Array State := #[start]
  let mut seen : List State := [start]
  let mut stats : Stats := default
  for k in [:1000] do
    if k≥queue.size then break
    let s := queue[k]!
    if (tails.any (fun fs => fs.drop 17 |>.any (fun f => f.c0==g.rows[s.player]!.center))) then
      throw "outer-tail reached"
    for d in [:4] do
      if k=0 && d==(if r=0 then 2 else 0) then continue
      stats := {stats with actions:=stats.actions+1}
      let z ← transition g s d
      let pred := poseStep g s.player s.cells[s.player]!.h d
      match z,pred with
      | none, none => pure ()
      | some t, none => if t.status  !=  2 then throw "unexpected live"
      | some t, some (q,th) =>
        if !checkLive g t q th then throw "state differs from pose"
        if let some j := normalCutPoses.findIdx? (fun (u,_) => u==q) then
          let destH := normalCutPoses[j]!.2
          if (th+4-destH)%2  !=  0 then throw "bad cut direction"
          if j != i && j != (i+2)%4 then throw "crossing switched channel"
          stats := {stats with returns := stats.returns+1, crossings := stats.crossings+(if j != i then 1 else 0), normalWitness := stats.normalWitness || (j != i && r==0 && th==destH)}
        else if !seen.contains t then
          seen := t::seen
          queue := queue.push t
      | none, some _ => throw "unexpected blocked"
    stats := {stats with processed:=stats.processed+1}
  if stats.processed  !=  queue.size then throw "BFS exhausted budget"
  return stats

def checkCrossing : Except String (Nat×Nat×Nat×Nat×Nat) := do
  let g := crossingGeometry
  if !checkGeometry g.rows then throw "bad crossing geometry"
  if normalCutPoses.length != 4 then throw "cuts missing"
  let mut total : Nat×Nat×Nat×Nat×Nat := (0,0,0,0,0)
  for i in [:4] do
    for r in [0,2] do
      let s ← checkRoot i r
      let (a,b,c,d,e) := total
      total := (a+s.processed,b+s.actions,c+s.returns,d+s.crossings,e+(if s.normalWitness then 1 else 0))
  return total


theorem core_size : crossingCore.1.length=49 := by native_decide
theorem crossing_size : crossingCells.length=141 := by native_decide
theorem crossing_geometry_verified : checkGeometry crossingGeometry.rows=true := by native_decide

def crossTest (x : Except String (Nat×Nat×Nat×Nat×Nat)) : Bool :=
  match x with | .ok n => n==(278,1104,12,4,4) | .error _ => false
theorem crossTestSound (x : Except String (Nat×Nat×Nat×Nat×Nat)) (h : crossTest x=true) :
  x=.ok (278,1104,12,4,4) := by
  cases x with
  | error e => simp [crossTest] at h
  | ok n => have hn : n=(278,1104,12,4,4) := by simpa [crossTest] using h
            simp [hn]
theorem crossing_verified : crossTest checkCrossing=true := by native_decide
theorem crossing_counts : checkCrossing=.ok (278,1104,12,4,4) := crossTestSound _ crossing_verified

end HyperbolicBugma.CrossingTransport
