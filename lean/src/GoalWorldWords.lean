import GoalWitnessTrace
import TimerFrameActual
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalTransport HyperbolicBugma.GramInverse

/-- All possible consumed coordinates of a particular live action, with
missing cells retained for a separate membership check. -/
def actionWorldPoints (F : Frame) (d : Nat) : List Vec :=
  let Q:=nextFrame F d
  let B:=nextFrame Q 0
  [F.c0,(nextFrame F 0).c0,Q.c0,B.c0,(nextFrame B 0).c0]++
    (if d%2=1 then sideContacts F d else [])

def firstSafeWorld (x : Vec) : Bool :=
  decide (nonpos (forward seam0.v x)) && !parkedCells.contains x && !goalCells.contains x

def actionWorldSafe (F : Frame) (d : Nat) : Bool :=
  decide (d<4) && (actionWorldPoints F d).all firstSafeWorld

def actionWorldOpen (F : Frame) (d : Nat) : Bool :=
  let Q:=nextFrame F d
  let A0:=nextFrame F 0
  let B:=nextFrame Q 0
  [F.c0,A0.c0,Q.c0,B.c0].all (fun x=>A.contains x) &&
    (if d%2=1 then (sideContacts F d).all (fun x=>A.contains x && (x==A0.c0 || x != Q.c0)) else true)

def goalWorldWord (F : Frame) : List Nat→Bool
  | []=>false
  | d::ds=>if ds.isEmpty then decide (d<4) && ((nextFrame F d).c0==goalCells[0]!)
    else actionWorldSafe F d && actionWorldOpen F d && goalWorldWord (nextFrame F d) ds

/- The concrete ten- and twenty-input terminal words have no fixed
goal or parked object in any chosen live action's consumed coordinates.
The final step is the unique attack on the actual 11 enemy. -/
set_option maxHeartbeats 0 in
theorem world_goal_words_verified :
    (gramValid startFrame=true ∧ det startFrame=Phi.one) ∧
    (gramValid reverseFrame=true ∧ det reverseFrame=Phi.one) ∧
    goalWorldWord startFrame normalWinWord=true ∧
    goalWorldWord reverseFrame reverseWinWord=true := by native_decide

end HyperbolicBugma.GoalSpur
