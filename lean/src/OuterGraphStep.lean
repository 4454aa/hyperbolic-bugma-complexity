import OuterPoseGraphCore
import TimerSentinel
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000

theorem winning_move_member {n p h d e eh v vh td : Nat} {U : Network} (hU : buildPeriodic n=some U)
    (hG : GoalLabels n e eh v vh) (hp : p<(pFrames n).size) (hh : h<4) (hd : d<4)
    (hs : step (timerInitialGeometry n) p ((h+d)%4)=some (e,td)) : (d,win U)∈U.base[4*p+h]! := by
  have hgo:=periodic_goal hU
  have hq := indexed_center (fs:=pFrames n) hgo
  have he : U.goals.1=e:=array_center_inj (pFrames_nodup n) hq.1 hG.1 (hq.2.1.trans hG.2.2.2.2.1.symm)
  exact winning_move_member_core hU hp hh hd (by rwa [he])

end HyperbolicBugma.GlobalTransport
