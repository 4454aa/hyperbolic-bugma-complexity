import RoomTransport
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
def sideContacts (F : Frame) (d : Nat) : List Vec :=
  events1.map fun e=>baseTransform (getRow [] 0 F) d 0 e.center

end HyperbolicBugma.GoalSpur
