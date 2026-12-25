import QuickQueryWire
import CutPortPose
import GoalWorldLift
import RootRepresentatives
import DihedralFrame

namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Orient the world's actual normal cut by its carried-heart forward
axis. A reflected compact lock still has a positive oriented frame
because its local side axis is reflected a second time. -/
def wireRefFrame (i : Nat) : Frame :=
  let b:=(i%8)/4
  compose (lockFrame (i/8) b)
    (compose (compactCutFrame (i%4)) (dihedralFrame 0 (b==1)))

def wireRefFrameOK (i : Nat) : Bool :=
  let F:=wireRefFrame i
  gramValid F && decide (det F=Phi.one) &&
  (F.c0==portPoint false (i/8) (i%8)) &&
  ((nextFrame F 0).c0==portPoint true (i/8) (i%8))

def worldWireMap : Index := indexOf (periodicMap 4).toArray

/-- This checks only the finite chosen action footprint in a reference
world frame, not every pose of a full BFS-based atlas. -/
def worldWirePointSafe (gi : Nat) (x : Vec) : Bool :=
  wordAllowed gi x && !parkedCells.contains x &&
    x != goalCells[0]! && x != goalCells[1]!

def worldWireActionOpen (idx : Index) (F : Frame) (d : Nat) : Bool :=
  let Q:=nextFrame F d
  let A0:=nextFrame F 0
  let B:=nextFrame Q 0
  [F.c0,A0.c0,Q.c0,B.c0].all (fun x=>(idx.get? x).isSome) &&
    (if d%2==1 then (HyperbolicBugma.GoalSpur.sideContacts F d).all
      (fun x=>(idx.get? x).isSome && (x==A0.c0 || x != Q.c0)) else true)

def worldWireAction (idx : Index) (gi : Nat) (F : Frame) (d : Nat) : Bool :=
  decide (d<4) && (wordPoints F d).all (worldWirePointSafe gi) &&
    worldWireActionOpen idx F d

def worldWireRun (idx : Index) (gi : Nat) (F : Frame) : List Nat→Option Frame
  | []=>some F
  | d::ds=>if worldWireAction idx gi F d then worldWireRun idx gi (nextFrame F d) ds else none

def worldWireOne (idx : Index) (c : SafeWireWord) : Bool :=
  match ownerGroup c.src with
  | none=>false
  | some gi=>
    decide (c.src/2<32 ∧ c.dst/2<32) &&
    (worldWireRun idx gi (wireRefFrame (c.src/2)) c.dirs == some (wireRefFrame (c.dst/2)))

def worldWireChecked : Bool :=
  (List.range 32).all wireRefFrameOK && safeWireWords.all (worldWireOne worldWireMap)

end HyperbolicBugma.GlobalTransport
