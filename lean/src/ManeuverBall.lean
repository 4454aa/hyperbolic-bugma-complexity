import BallFootprint
import FullAtlasGeometry
namespace HyperbolicBugma.ManeuverBall
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.NearTransport HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic

def maneuverG : Geometry := fullG ball3.toArray
def center : Nat := (centerIndex maneuverG.rows origin.c0).getD 0

def poseRun (g:Geometry) : (Nat×Nat)→List Nat→Option (Nat×Nat)
  | u,[]=>some u
  | u,d::ds=> (poseStep g u.1 u.2 d).bind (fun v=>poseRun g v ds)

/-- Fixed short actual action words; one pentagonal loop changes heading
by one quarter-turn, and a second word reverses it. -/
def orientWord (h k:Nat) : List Nat :=
  match (k+4-h)%4 with
  | 0=>[]
  | 1=>[0,3,2,1,0]
  | 2=>[0,1,2,2,3,0,1,1]
  | _=>[0,1,2,3,0]

def checkOrient : Bool :=
  (List.range 4).all (fun h=>(List.range 4).all (fun k=>
    poseRun maneuverG (center,h) (orientWord h k) == some (center,k)))

def checkMoves : Bool :=
  (List.range 4).all (fun h=>(List.range 4).all (fun d=>
    (poseStep maneuverG center h d).isSome))

set_option maxHeartbeats 0 in
theorem orient_checked : checkOrient=true := by native_decide
set_option maxHeartbeats 0 in
theorem moves_checked : checkMoves=true := by native_decide

theorem orientation_word {h k:Nat} (hh:h<4) (hk:k<4) :
    poseRun maneuverG (center,h) (orientWord h k)=some (center,k) := by
  have H:=List.all_eq_true.mp orient_checked h (List.mem_range.mpr hh)
  exact beq_iff_eq.mp (List.all_eq_true.mp H k (List.mem_range.mpr hk))

theorem move_exists {h d:Nat} (hh:h<4) (hd:d<4) :
    ∃ v,poseStep maneuverG center h d=some v := by
  have H:=List.all_eq_true.mp moves_checked h (List.mem_range.mpr hh)
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp H d (List.mem_range.mpr hd))
end HyperbolicBugma.ManeuverBall
