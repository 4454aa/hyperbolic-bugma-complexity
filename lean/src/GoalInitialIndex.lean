import PeriodicFrameGramCore
import PeriodicInitialStock
import GaugeStepCore
import GoalIsolation
import StraightFrames
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RayPaths HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


theorem goal_initial_exact (n : Nat) :
    ∃ e eh v vh,
      e<(pFrames n).size ∧ v<(pFrames n).size ∧ eh<4 ∧ vh<4 ∧
      (pFrames n)[e]!.c0=goalCells[0]! ∧ (pFrames n)[v]!.c0=goalCells[1]! ∧
      step (timerInitialGeometry n) e eh=some (v,vh) ∧
      initialGoalObjects n=some [(e,11,eh),(v,101,vh)] := by
  obtain ⟨⟨e,he⟩,⟨v,hv⟩⟩:=goal_index_exists n
  have he':(fromFrames (pFrames n)).index.get? goalCells[0]! =some e:=he
  have hv':(fromFrames (pFrames n)).index.get? goalCells[1]! =some v:=hv
  obtain ⟨heB,heC,_⟩:=indexed_center he'
  obtain ⟨hvB,hvC,_⟩:=indexed_center hv'
  let H:=goalHeartFrame
  let E:=nextFrame H 0
  have hHG : gramValid H=true:=goal_heart_frame.1
  have hHC : H.c0=goalCells[1]!:=goal_heart_frame.2.1
  have hEC : E.c0=goalCells[0]!:=by
    change (nextFrame H (0:Fin 4).val).c0=goalCells[0]!
    rw [←neighbor_index H (0:Fin 4)]
    exact goal_heart_frame.2.2
  have hEG : gramValid E=true:=nextFrame_gram H (0:Fin 4) hHG
  obtain ⟨j,rev,hj⟩:=dihedral_frame_neighbors E (pFrames n)[e]! hEG
    (periodic_frame_gram_at heB) (hEC.trans heC.symm)
  let eh:=inverseGauge j rev 2
  have ehB : eh<4:=inverseGauge_lt _ _ _
  have hAdj : (neighborsOf (pFrames n)[e]!)[eh]! =goalCells[1]! := by
    rw [hj eh ehB,gauge_inverse _ _ (by decide : 2<4)]
    change (neighborsOf E)[(2:Fin 4).val]! = goalCells[1]!
    rw [neighbor_index E (2:Fin 4)]
    exact (next_back H (0:Fin 4)).trans hHC
  obtain ⟨k,rev',hk⟩:=dihedral_frame_neighbors H (pFrames n)[v]! hHG
    (periodic_frame_gram_at hvB) (hHC.trans hvC.symm)
  let back:=inverseGauge k rev' 0
  have hbB : back<4:=inverseGauge_lt _ _ _
  have hBack : (neighborsOf (pFrames n)[v]!)[back]! = (pFrames n)[e]!.c0 := by
    rw [hk back hbB,gauge_inverse _ _ (by decide : 0<4)]
    exact goal_heart_frame.2.2.trans heC.symm
  have hLink : (fromFrames (pFrames n)).index.get? ((neighborsOf (pFrames n)[e]!)[eh]!)=some v := by rwa [hAdj]
  let vh:=(back+2)%4
  have hStep : step (timerInitialGeometry n) e eh=some (v,vh) :=
    atlas_step_some (pFrames n) (timerInitialGeometry n).sweep heB ehB hbB hLink
      (periodic_frame_gram_at hvB) hBack
  have hp : posesOf (periodicAtlas n) goalCells[0]! goalCells[1]! =some (4*e+eh,4*e+(eh+2)%4) := by
    unfold posesOf
    simp only [he,bind,Option.bind]
    have hh:=neighbor_find_unique (pFrames n)[e]! (periodic_frame_gram_at heB) ehB hAdj
    change (((fromFrames (pFrames n)).rows[e]!.adjacent.findIdx? (fun q=>q==goalCells[1]!)).bind _)=_
    rw [row_neighbors_eq _ _ heB,hh]
    rfl
  refine ⟨e,eh,v,vh,heB,hvB,ehB,by unfold vh;omega,heC,hvC,hStep,?_⟩
  unfold initialGoalObjects
  simp only [hp,bind,Option.bind]
  rw [show (4*e+eh)/4=e by omega,show (4*e+eh)%4=eh by omega,hStep]
  rfl
end HyperbolicBugma.GlobalTransport
