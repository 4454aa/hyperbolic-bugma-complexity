import EmptyFastBridge
import OutsideTransition
import PeriodicReference
import FrameUniqueness

namespace HyperbolicBugma.NearTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.OutsideBasic

def localBase (T : Atlas) (p h : Nat) : Frame :=
  compose T.frames[p]! (rotationFrame ⟨h%4,Nat.mod_lt _ (by decide)⟩)

def localIndex (T : Atlas) (F : Frame) (x : Frame) : Option Nat := T.index.get? (shift F x.c0)

def localFrames (T : Atlas) (F : Frame) : List Frame :=
  ball3.filter (fun x=>(localIndex T F x).isSome)

def localGeom (fs : List Frame) : Geometry :=
  let rs:=rowsOf fs
  ⟨rs,fun p port h k=>if k != 1 then none else some (eventsAt rs p port h)⟩

def mapLocal (T : Atlas) (F : Frame) (g : Geometry) (q : Nat) : Option Nat :=
  T.index.get? (shift F g.rows[q]!.center)

def mapLocalHeading (T : Atlas) (F : Frame) (g : Geometry) (q h : Nat) : Option Nat := do
  let i ← mapLocal T F g q
  T.rows[i]!.adjacent.findIdx? (fun x=>x==shift F g.rows[q]!.adjacent[h]!)

def globalCode (T : Atlas) (F : Frame) (g : Geometry) (p h : Nat) : Option Nat := do
  let q ← mapLocal T F g p
  let hd ← mapLocalHeading T F g p h
  return 4*q+hd

def fixtureGoal (T : Network) (F : Frame) (g : Geometry) (r v : Nat) : Option State := do
  let (a,ah) ← step g 0 0
  let rh ← g.rows[r]!.links.findIdx? (fun x=>x==some v)
  let (_,vh) ← step g r rh
  let s : State := ⟨Array.replicate g.rows.size default,0,0⟩
  return write (write (write (write s 0 1 0) a 103 ah) r 11 rh) v 101 vh

def findLocal (T : Atlas) (F : Frame) (fs : List Frame) (q : Nat) : Option Nat :=
  fs.findIdx? (fun x=>localIndex T F x==some q)

def inLocal (T : Atlas) (F : Frame) (q : Nat) : Bool :=
  ball3.any (fun x=>localIndex T F x==some q)

def outsideParking (T : Atlas) (F : Frame) (g : Geometry) (park : List Vec) (q : Nat) : Bool :=
  match mapLocal T F g q with
  | none=>true
  | some i=>!(park.contains T.points[i]!)

/-- This is the complete set of board queries consumed by the initial
scan when at most one heart is attached. For a 103 heart the next ray
cell is read as the sentinel that terminates the scan. -/
def initialReads (g : Geometry) (s : State) : List Nat :=
  s.player::((ray g s.player s.cells[s.player]!.h).take 2).map Prod.fst

/-- A conservative finite local support for an action in the empty
one-heart fixture; it includes queried collision cells, first two
ray cells, both endpoints and a possible straight-push destination. -/
def movementReads (g : Geometry) (s : State) (d : Nat) : List Nat :=
  let p:=s.player
  let h:=s.cells[p]!.h
  let port:=(h+d)%4
  let initial:=initialReads g s
  match step g p port with
  | none=>initial
  | some (q,td)=>
    let nh:=(td+4-d)%4
    let target:=(step g q nh).map Prod.fst
    let contacts:=if d%2=1 && target.isSome && !(enemy s.cells[q]!.id) then (eventsAt g.rows p port h).filterMap Event.cell else []
    initial++[q]++(if enemy s.cells[q]!.id then ((step g q s.cells[q]!.h).map Prod.fst).toList else target.toList++contacts)

def checkAction (T : Network) (F : Frame) (g : Geometry) (s : State)
    (park : List Vec) (p h d : Nat) (goal : Option Nat) : Bool :=
  let safe := outsideParking T.atlas F g park
  let expected := fastStep T.atlas p h d
  let incoming := step g 0 d
  let attack := incoming.any (fun v=>goal==some v.1)
  (movementReads g s d).all safe &&
    match transition g s d with
    | .error _=>false
    | .ok none=>expected.isNone && !attack
    | .ok (some t)=>
      if t.status==2 then expected.isNone && !attack
      else if t.status==1 then
        attack && (List.range s.cells.size).all (fun i=>safe i || t.cells[i]! ==s.cells[i]!)
      else
        globalCode T.atlas F g t.player t.cells[t.player]!.h==expected &&
        !(expected.isNone) && (scan g t t.player).length==1 &&
        ((scan g t t.player).head?.map (fun x=>x.2.2))==some 103 &&
        (List.range s.cells.size).all (fun i=>safe i || t.cells[i]! ==s.cells[i]!)

/-- Construct the exact 45-cell chart of the original localChecker.
The actual goal pair is retained when both cells are present. Otherwise
a remote isolated live goal is used; this is the original checker's
local convention. -/
def checkPoseNear (T : Network) (park : List Vec) (p h : Nat) (ds : List Nat) : Bool := Id.run do
  let F:=localBase T.atlas p h
  let fs:=localFrames T.atlas F
  let occupied:=fs.filter (fun x=>park.contains (shift F x.c0))
  let r:=findLocal T.atlas F fs T.goals.1
  let v:=findLocal T.atlas F fs T.goals.2
  if occupied.isEmpty && r.isNone && v.isNone then return true
  let both:=r.isSome && v.isSome
  let g:=if both then localGeom fs else geometryOf fs
  let mut goal:=none
  let mut start:=none
  if let (some rr,some vv) := (r,v) then
    goal:=some rr
    start:=fixtureGoal T F g rr vv
    let a:=(step g 0 0).map Prod.fst
    if rr==0 || vv==0 || a==some rr || a==some vv then return true
  else
    if v.isSome then return false
    start:=fixture g 0 0
  let some s:=start | return false
  let safe := outsideParking T.atlas F g park
  if !(safe 0) || !(scan g s 0).all (fun x=>safe x.1) then return false
  return ds.all (fun d=>checkAction T F g s park p h d goal)

def checkOwnerNear (T : Network) (park : List Vec) (own : Array (Option Nat)) : Bool :=
  (List.range own.size).all fun code =>
    if own[code]!.isNone then true else
    let ds := match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>[0,1,2,3]
      | some r=>[if r%2=0 then 2 else 0]
    checkPoseNear T park (code/4) (code%4) ds

/-- Every successful local check guarantees equality on all forbidden
    parking cells for any live or winning output. -/
theorem checkAction_outside {T : Network} {F : Frame} {g : Geometry} {s t : State}
    {park : List Vec} {p h d : Nat} {goal : Option Nat}
    (hc : checkAction T F g s park p h d goal=true)
    (ht : transition g s d=.ok (some t)) (hl : t.status≠2)
    {i : Nat} (hi : i<s.cells.size) (hp : outsideParking T.atlas F g park i=false) :
    t.cells[i]! = s.cells[i]! := by
  unfold checkAction at hc
  rw [ht] at hc
  simp only [hl,beq_iff_eq,if_false,Bool.and_eq_true] at hc
  by_cases hw : t.status=1
  · simp only [hw,if_true,Bool.and_eq_true] at hc
    have H := List.all_eq_true.mp hc.2.2 i (List.mem_range.mpr hi)
    simpa [hp] using H
  · simp only [hw,if_false,Bool.and_eq_true] at hc
    have H := List.all_eq_true.mp hc.2.2 i (List.mem_range.mpr hi)
    simpa [hp] using H

end HyperbolicBugma.NearTransport
