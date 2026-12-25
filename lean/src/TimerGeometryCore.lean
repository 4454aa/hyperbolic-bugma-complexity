import LongLockCore
import PeriodicAtlas
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.Physical
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
def timerInitialGeometry (n : Nat) : Geometry :=
  let T:=periodicAtlas n
  ⟨T.rows,fun p d h k=>
    if k=1 then some (LongLock.contacts T.rows events1 p d h)
    else if k=2 then some (LongLock.contacts T.rows events2 p d h)
    else none⟩

end HyperbolicBugma.GlobalTransport
