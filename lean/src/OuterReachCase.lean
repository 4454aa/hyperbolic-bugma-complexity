import OuterTransferCore
import OuterCaseWindow
import OuterGeometryAudit
import ExtendedQueryAudit
import CutPortPose
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.NearTransport HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000

/-- At the actual outward direction of a cut, the reference certificate
provides a complete world-action case, with no assumptions about any
unselected inward action inside the compact lock. -/
theorem TimerCutData.outer_root_case {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true) :
    WorldActionCase n
      (localBase (periodicAtlas n) (compactIndex n D.l D.b D.c.p) (compactHeading n D.l D.b D.c.p D.c.h))
      ⟨if D.rev then 0 else 2,by cases D.rev <;> decide⟩ := by
  let k:=4*D.b+D.j
  let r:=if D.rev then 1 else 0
  have hk:k<8:=by have:=D.hb;have:=D.hj;dsimp [k];omega
  have hr:r<2:=by dsimp [r];cases D.rev <;> decide
  have hp:=D.real_port_pose hn hU
  have hp' : U.ports[2*(8*D.l+k)+r]! =
      4*compactIndex n D.l D.b D.c.p+compactHeading n D.l D.b D.c.p D.c.h := by
    simpa [k,r,Nat.add_assoc] using hp
  have H:=outer_root_case_of_port hn hT hU hcheck hsingle hDiag hExt D.hl hk hr
    (inverseGauge_lt _ _ _) hp'
  have he : (if r=0 then 2 else 0)=(if D.rev then 0 else 2) := by dsimp [r];cases D.rev <;> decide
  have he' : (⟨if r=0 then 2 else 0,by split <;> decide⟩ : Fin 4) =
      ⟨if D.rev then 0 else 2,by cases D.rev <;> decide⟩ := Fin.ext he
  exact he' ▸ H

/-- Every ordinary pose reached by an actual prefix, with its real carrier
pose code, receives all four reference classification cases. -/
theorem TimerCutData.outer_ordinary_case {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    {p h i : Nat} (hp : p<(pFrames n).size) (hh : h<4)
    (hcut : U.cut[p]!.isSome=false)
    (w : FastDistances.Walk (next U (2*(8*D.l+4*D.b+D.j)+(if D.rev then 1 else 0))) (special U) (4*p+h) i) (d : Fin 4) :
    WorldActionCase n (localBase (periodicAtlas n) p h) d := by
  let k:=4*D.b+D.j
  let r:=if D.rev then 1 else 0
  have hk:k<8:=by have:=D.hb;have:=D.hj;dsimp [k];omega
  have hr:r<2:=by dsimp [r];cases D.rev <;> decide
  have hw : FastDistances.Walk (next U (2*(8*D.l+k)+r)) (special U) (4*p+h) i := by
    simpa [k,r,Nat.add_assoc] using w
  exact outer_ordinary_case_of_walk hn hT hU hcheck hsingle hDiag hExt D.hl hk hr hp hh hcut hw d
end HyperbolicBugma.GlobalTransport
