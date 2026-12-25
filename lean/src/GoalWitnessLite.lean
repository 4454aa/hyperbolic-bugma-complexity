import GoalSpur
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.CrossingTransport HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.Game

def normalWinWord : List Nat := [2,2,2,2,2,2,2,2,2,2]
def reverseWinWord : List Nat := [0,0,0,0,1,2,3,0,1,1,2,3,0,1,2,2,2,2,2,2]
def normalPortWord : List Nat := [2,2,2,2,1,2,3,0,1,1,2,3,0,1,2,2,2,2]
def reversePortWord : List Nat := [0,0,0,0,1,2,3,0,1,1,2,3,0,1,0,0,0,0]

def windowOK (F : Frame) : Bool :=
  ball3.all (fun f=>decide (nonpos (forward seam0.v (shift F f.c0))))

/-- Explicit genuine words. No shortest-path claim is needed to
certify a usable upper witness: every direction is evaluated using
the original Lean transition and the exact checked local geometry. -/
def followReal (ix : Index) (F : Frame) : List Nat→Except String (Option Frame)
  | []=>.ok (some F)
  | d::ds=>do
    if !windowOK F then throw "window"
    let c:=localOutcome ix F d
    if c==2 then
      if ds.isEmpty then return none else throw "early win"
    else if c==1 then
      match fastFrameStep ix F d with
      | none=>throw "missing pose"
      | some Q=>followReal ix Q ds
    else throw "not live"

def winWordCheck (r : Except String (Option Frame)) : Bool :=
  match r with | .ok none=>true | _=>false

def portWordCheck (G : Frame) (r : Except String (Option Frame)) : Bool :=
  match r with | .ok (some F)=>frameKey F==frameKey G | _=>false

def goalWordsChecked : Bool :=
  let ix:=indexOf A.toArray
  winWordCheck (followReal ix startFrame normalWinWord) &&
  winWordCheck (followReal ix reverseFrame reverseWinWord) &&
  portWordCheck reverseFrame (followReal ix startFrame normalPortWord) &&
  portWordCheck startFrame (followReal ix reverseFrame reversePortWord)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem goal_words_verified : goalWordsChecked=true := by native_decide


end HyperbolicBugma.GoalSpur
