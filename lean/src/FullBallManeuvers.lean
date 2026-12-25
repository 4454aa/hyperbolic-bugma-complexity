import GaugeManeuverSweep
import AtlasBallSteps
import BallSymmetry
namespace HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.HaloTransport HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PushFrame HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CarrierProjection
open HyperbolicBugma.GaugeManeuverChart HyperbolicBugma.GaugeManeuverSweep HyperbolicBugma.ManeuverLift
open HyperbolicBugma.ManeuverWordsLift HyperbolicBugma.ManeuverBall HyperbolicBugma.NearTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
attribute [local irreducible] center ball3
set_option maxHeartbeats 50000

theorem ball_unique : (ball3.toArray.toList.map Frame.c0).Nodup := by native_decide
theorem center_valid : center<ball3.toArray.size ∧ ball3.toArray[center]!.c0=origin.c0 := by native_decide
theorem ball_source_gram : ∀ i<ball3.toArray.size,gramValid ball3.toArray[i]! = true := by
  intro i hi
  have hm:ball3.toArray[i]!∈ball3:=by
    rw [getElem!_pos ball3.toArray i hi]
    exact by simpa only [List.toList_toArray] using (Array.mem_toList.mpr (Array.getElem_mem hi))
  exact (ball_gram hm).1
theorem ball_source_det : ∀ i<ball3.toArray.size,det ball3.toArray[i]! = Phi.one := by
  intro i hi
  have hm:ball3.toArray[i]!∈ball3:=by
    rw [getElem!_pos ball3.toArray i hi]
    exact by simpa only [List.toList_toArray] using (Array.mem_toList.mpr (Array.getElem_mem hi))
  exact (ball_gram hm).2

/-- Radius-three center containment, at an arbitrary actual atlas position. -/
def WideAt (ts:Array Frame) (p:Nat) : Prop :=
  p<ts.size ∧ ∀ F∈ball3,shift ts[p]! F.c0∈ts.toList.map Frame.c0

theorem wide_embedding {ts:Array Frame} {p:Nat}
    (H:WideAt ts p) (Hn:(ts.toList.map Frame.c0).Nodup)
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one) :
    GaugeEmbedding ts[p]! ball3.toArray ts := by
  refine ⟨Hg p H.1,Hd p H.1,ball_unique,Hn,ball_source_gram,Hg,ball_source_det,Hd,?_⟩
  intro i hi
  apply H.2
  rw [getElem!_pos ball3.toArray i hi]
  exact by simpa using (Array.mem_toList.mpr (Array.getElem_mem hi))

theorem wide_center {ts:Array Frame} {p:Nat} (E:GaugeEmbedding ts[p]! ball3.toArray ts)
    (hp:p<ts.size) :
    mapIndex ts[p]! ball3.toArray ts center=p := by
  have hh:=chart_frame E center_valid.1
  apply array_center_inj E.targetUnique hh.1 hp
  rw [hh.2.1,center_valid.2]
  exact congrArg Frame.c0 (compose_unit_right ts[p]!)

theorem heading_surj (off:Nat→Nat) (p h:Nat) (hh:h<4) :
    ∃ k<4,heading off p k=h := by
  refine ⟨(h+4-off p%4)%4,by omega,?_⟩
  unfold heading
  omega

/-- Actual orientation change at a wide carrier center, with a finite
action word of length at most eight. -/
theorem wide_orient {ts:Array Frame} {p h k:Nat}
    (H:WideAt ts p) (Hn:(ts.toList.map Frame.c0).Nodup)
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one) (hh:h<4) (hk:k<4) :
    ∃ ds,ds.length≤8 ∧ (∀ d∈ds,d<4)∧poseRun (fullG ts) (p,h) ds=some (p,k) := by
  let E:=wide_embedding H Hn Hg Hd
  let f:=mapIndex ts[p]! ball3.toArray ts
  let off:=mapOffset ts[p]! ball3.toArray ts
  obtain ⟨a,ha,ha'⟩:=heading_surj off center h hh
  obtain ⟨b,hb,hb'⟩:=heading_surj off center k hk
  have hc:f center=p:=wide_center E H.1
  have hp:poseRun (fullG ts) (f center,heading off center a) (orientWord a b)=some (f center,heading off center b):=by
    apply orient_global (chart_inj E)
    · exact fun _ _ _ _ hs=>chart_step E hs
    · exact fun _ _ _ _ _ hs he=>chart_sweep_cells E hs he
    · exact ha
    · exact hb
  rw [hc,ha',hb'] at hp
  refine ⟨orientWord a b,?_,orient_word_dirs a b,hp⟩
  unfold orientWord
  split <;> decide

/-- Every input direction is a legal pose move from a wide center, for
every possible attached-heart heading. -/
theorem wide_move {ts:Array Frame} {p h d:Nat}
    (H:WideAt ts p) (Hn:(ts.toList.map Frame.c0).Nodup)
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one) (hh:h<4) (hd:d<4) :
    ∃ q j,poseStep (fullG ts) p h d=some (q,j) := by
  let E:=wide_embedding H Hn Hg Hd
  let f:=mapIndex ts[p]! ball3.toArray ts
  let off:=mapOffset ts[p]! ball3.toArray ts
  obtain ⟨a,ha,ha'⟩:=heading_surj off center h hh
  obtain ⟨⟨q,j⟩,hm⟩:=move_exists ha hd
  have hm':poseStep (fullG ts) (f center) (heading off center a) d=some (f q,heading off q j):=
    poseStep_lift_cells (chart_inj E) hd hm (fun _ _ _ _ hs=>chart_step E hs)
      (fun H=>chart_sweep_cells E hm H)
  have hc:f center=p:=wide_center E H.1
  rw [hc,ha'] at hm'
  exact ⟨_,_,hm'⟩

end HyperbolicBugma.FullBallManeuvers
