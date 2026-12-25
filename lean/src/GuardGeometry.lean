import TailGlue
import GlobalGeometry

namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.TailFrame HyperbolicBugma.TailData
open HyperbolicBugma.GlobalGeometry

def activeFrames (fs : List Frame) (tails : List (List Frame)) (cutoff : Nat) : List Frame :=
  fs.filter (fun f=>!(tails.any (fun ts=>(ts.drop cutoff).any (fun t=>t.c0==f.c0))))

def centersSet (xs : List Vec) : Std.HashSet Vec := Id.run do
  let mut h : Std.HashSet Vec := {}
  for x in xs do h := h.insert x
  return h

def queryPoints (fs : List Frame) (rad : Nat) : List Vec :=
  let localPoints := (ball origin rad).map Frame.c0
  (centersSet (fs.flatMap (fun f=>localPoints.map (shift f)))).toList

def wallPoints (fs : List Frame) (tails : List (List Frame)) (cutoff rad : Nat) : List Vec :=
  let opens := centersSet (fs.map Frame.c0)
  (queryPoints (activeFrames fs tails cutoff) rad).filter (fun x=>!opens.contains x)

def contactsInside (rad : Nat) : Bool :=
  let coords := (ball origin rad).map Frame.c0
  ((canonical 1 touched1)++(canonical 2 touched2)).all (fun e=>coords.contains e.center)


def wallCheck (fs : List Frame) (tails : List (List Frame)) (cutoff rad : Nat) : Bool :=
  let walls := wallPoints fs tails cutoff rad
  walls.all (fun z=>decide (dot z z=Phi.one) && ((coshPhi 128).sub z.k).positive &&
    tails.all (fun ts=>separated (pairOfFrame ts[23]!) z Phi.one))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem contacts_ball4 : contactsInside 4=true := by native_decide

theorem lock_guards : wallCheck HyperbolicBugma.LongLock.cells HyperbolicBugma.LongLock.tails 18 4=true := by native_decide
theorem cross_guards : wallCheck HyperbolicBugma.CrossingTransport.crossingCells HyperbolicBugma.CrossingTransport.tails 18 4=true := by native_decide

theorem never_open_guard {fs : List Frame} {tails : List (List Frame)} {cutoff rad : Nat}
    (hc : wallCheck fs tails cutoff rad=true) {z : Vec}
    (hz : z∈wallPoints fs tails cutoff rad) {ts : List Frame} (ht : ts∈tails) (n : Nat) :
    (walkAxis n ts[23]!).c0≠z := by
  have hw := List.all_eq_true.mp hc z hz
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  have hh := separated_sound (List.all_eq_true.mp hw.2 ts ht) n
  rw [← center_walkAxis] at hh
  intro h
  rw [h,hw.1.1] at hh
  contradiction

end HyperbolicBugma.GuardGeometry
