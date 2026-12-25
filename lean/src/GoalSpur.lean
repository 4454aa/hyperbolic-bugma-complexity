import SideContactsCore
import ReadAudit
import GoalIsolation
import NearTransport

namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.CrossingTransport HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Game
open HyperbolicBugma.NearTransport

def startFrame : Frame := compose (compose (lockFrame 0 1) (compactCutFrame 1)) reflectFrame
def reverseFrame : Frame := turnFrame startFrame 2

theorem root_geometry :
    startFrame.c0=portPoint false 0 5 ∧
    (nextFrame startFrame 0).c0=portPoint true 0 5 ∧ gramValid startFrame=true := by native_decide

def isOpen (ix : Index) (x : Vec) : Bool := (ix.get? x).isSome

def frameKey (F : Frame) : Vec×Vec := (F.c0,(nextFrame F 0).c0)


def fastFrameStep (ix : Index) (F : Frame) (d : Nat) : Option Frame :=
  let q:=nextFrame F d
  let a:=nextFrame F 0
  let b:=nextFrame q 0
  if !(isOpen ix q.c0 && isOpen ix a.c0 && isOpen ix b.c0) then none
  else if d%2==1 && (sideContacts F d).any (fun v=>!isOpen ix v || (v != a.c0 && v==q.c0)) then none
  else some q

def chartFrames (ix : Index) (F : Frame) : List Frame :=
  ball3.filter (fun f=>isOpen ix (shift F f.c0))

def goalLocal (F : Frame) (fs : List Frame) (i : Nat) : Option Nat :=
  fs.findIdx? (fun x=>shift F x.c0==goalCells[i]!)

def fixturePair (g : Geometry) (r v : Nat) : Option State := do
  let (a,ah) ← step g 0 0
  let rh ← g.rows[r]!.links.findIdx? (fun x=>x==some v)
  let (_,vh) ← step g r rh
  let s : State := ⟨Array.replicate g.rows.size default,0,0⟩
  return write (write (write (write s 0 1 0) a 103 ah) r 11 rh) v 101 vh

def mappedPose (F : Frame) (g : Geometry) (p h : Nat) : Vec×Vec :=
  (shift F g.rows[p]!.center,shift F g.rows[p]!.adjacent[h]!)

def parkingSafe (F : Frame) (g : Geometry) (p : Nat) : Bool :=
  !(parkedCells.contains (shift F g.rows[p]!.center))

/-- Result code: 0=illegal/dead, 1=live, 2=winning; 3=missing table,
4=unexpected state, 5=parking footprint violated, 6=chart mismatch. -/
def localOutcome (ix : Index) (F : Frame) (d : Nat) : Nat := Id.run do
  let fs:=chartFrames ix F
  let r:=goalLocal F fs 0
  let v:=goalLocal F fs 1
  let both:=r.isSome && v.isSome
  let g:=if both then localGeom fs else geometryOf fs
  let start:=match r,v with | some e,some a=>fixturePair g e a | _,_=>fixture g 0 0
  let some s:=start | return 6
  if (goalCells.contains F.c0) || (goalCells.contains (nextFrame F 0).c0) then return 4
  if mappedPose F g 0 0 != frameKey F then return 6
  if !HyperbolicBugma.ReadAudit.actionReads (parkingSafe F g) g s d then return 5
  let expected:=fastFrameStep ix F d
  let attack:=(nextFrame F d).c0==goalCells[0]!
  match transition g s d with
  | .error _=>return 3
  | .ok none=>return if expected.isNone && !attack then 0 else 4
  | .ok (some t)=>
    if t.status==2 then return if expected.isNone && !attack then 0 else 4
    if !(List.range s.cells.size).all (fun i=>parkingSafe F g i || t.cells[i]! == s.cells[i]!) then return 5
    if t.status==1 then return if attack then 2 else 4
    let some u:=expected | return 4
    if mappedPose F g t.player t.cells[t.player]!.h != frameKey u then return 6
    if (scan g t t.player).length != 1 || ((scan g t t.player).head?.map (fun x=>x.2.2)) != some 103 then return 4
    return 1

structure Node where
  F : Frame
  cost : Nat
  deriving Repr, Inhabited

def cut (F : Frame) : Bool := portCenters.contains F.c0

def nodeSeen (ls : Array Node) (F : Frame) : Bool := ls.any (fun x=>frameKey x.F==frameKey F)

/-- Local closure of the exact goal spur, no global atlas/index or
precomputed whole-map edge array. The proof checks the full consumed
radius-three chart on every visited pose. -/
def auditSpur (rev : Bool) : Nat×Nat×Nat×List (Nat×Nat×Nat) := Id.run do
  let ix:=indexOf A.toArray
  let root:=if rev then reverseFrame else startFrame
  let mut queue : Array Node := #[⟨root,0⟩]
  let mut wins:=100000
  let mut dest:=100000
  let mut bad : List (Nat×Nat×Nat) := []
  for j in [:500] do
    if j≥queue.size then break
    let N:=queue[j]!
    let F:=N.F
    if j>0 && cut F then
      if frameKey F==frameKey (if rev then startFrame else reverseFrame) then dest:=min dest N.cost
      else bad:=(j,4,7)::bad
      continue
    if !(ball3.all (fun f=>decide (nonpos (forward seam0.v (shift F f.c0))))) then
      bad:=(j,4,8)::bad
      continue
    let ds:=if j==0 then [if rev then 0 else 2] else [0,1,2,3]
    for d in ds do
      let c:=localOutcome ix F d
      if c≥3 then bad:=(j,d,c)::bad
      else if c==2 then wins:=min wins (N.cost+1)
      else if c==1 then
        if let some Q:=fastFrameStep ix F d then
          if frameKey Q != frameKey root && !(nodeSeen queue Q) then queue:=queue.push ⟨Q,N.cost+1⟩
        else bad:=(j,d,9)::bad
  return (queue.size,wins,dest,bad.reverse)

end HyperbolicBugma.GoalSpur
