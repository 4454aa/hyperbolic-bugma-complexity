import AtlasStepSimple
import LongLockCore

namespace HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.HaloTransport HyperbolicBugma.EmptyFastBridge

/-- The exact global geometry of an arbitrary finite oriented hyperbolic
map. The same canonical sweep function used by both original long lock
and crossing definitions is supplied for all consumed depths. -/
def fullG (fs : Array Frame) : Geometry :=
  let rows:=(fromFrames fs).rows
  ⟨rows,fun p d h k=>if k=1 then some (LongLock.contacts rows events1 p d h)
    else if k=2 then some (LongLock.contacts rows events2 p d h) else none⟩

theorem full_rows (fs : Array Frame) : (fullG fs).rows=(fromFrames fs).rows := rfl

theorem full_step (fs : Array Frame) (p d : Nat) :
    step (fullG fs) p d=step (atlasG fs) p d := rfl

theorem full_sweep (fs : Array Frame) (p d h : Nat) {k : Nat} (hk:k=1∨k=2) :
    (fullG fs).sweep p d h k =
      some (LongLock.contacts (fromFrames fs).rows (if k=1 then events1 else events2) p d h) := by
  rcases hk with rfl|rfl <;> rfl

theorem full_sweep1 (fs : Array Frame) (p d h : Nat) :
    (fullG fs).sweep p d h 1=some (eventsAt (fullG fs).rows p d h) := by
  change some (LongLock.contacts (fromFrames fs).rows events1 p d h)=some (eventsAt (fromFrames fs).rows p d h)
  rw [←contacts_canonical]
  rfl

theorem full_step_semantics {fs : Array Frame} {p d q td : Nat}
    (hs:step (fullG fs) p d=some (q,td)) :
    p<fs.size ∧ d<4 ∧ q<fs.size ∧ td<4 ∧
    (fromFrames fs).index.get? ((neighborsOf fs[p]!)[d]!)=some q ∧
    fs[q]!.c0=(nextFrame fs[p]! d).c0 :=
  atlas_step_semantics ((full_step fs p d).symm.trans hs)

end HyperbolicBugma.FullAtlasGeometry
