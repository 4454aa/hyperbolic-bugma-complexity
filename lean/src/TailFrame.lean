import TailSeparation
import RoomTransport

namespace HyperbolicBugma.TailFrame
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.TailSeparation
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep

def pairOfFrame (F : Frame) : Vec×Vec :=
  (F.c0,Vec.sub (nextFrame F 2).c0 (Vec.scale phi F.c0))

/-- The algebraic recurrence of the tail is precisely the actual frame
    update used by the independent geometry engine. -/
theorem pair_nextFrame (F : Frame) :
    pairOfFrame (nextFrame F 2)=advance (pairOfFrame F) := by
  cases F
  simp [pairOfFrame,nextFrame,moveVec,eastBoost,rotate,rotateOnce,neg,
    unitK,unitX,unitY,shift,advance,Vec.sub,Vec.scale,Vec.add,phi,
    Phi.add,Phi.sub,Phi.mul,Phi.one,Phi.zero] <;> omega

def walkAxis : Nat → Frame → Frame
  | 0,F => F
  | n+1,F => nextFrame (walkAxis n F) 2

theorem pair_walkAxis (n : Nat) (F : Frame) :
    pairOfFrame (walkAxis n F)=ray n (pairOfFrame F) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walkAxis,pair_nextFrame,ray,ih]

theorem center_walkAxis (n : Nat) (F : Frame) :
    (walkAxis n F).c0=(ray n (pairOfFrame F)).1 :=
  congrArg Prod.fst (pair_walkAxis n F)

end HyperbolicBugma.TailFrame
