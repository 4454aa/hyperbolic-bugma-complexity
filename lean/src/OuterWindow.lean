import OuterChartCore
import NearTransport
import TimerPoseIdentify
import RowChart
import BallSymmetry
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.NearTransport
set_option maxHeartbeats 1000000

theorem chart_worldFootprint (A : ChartMove) (F : Frame) (d : Fin 4) :
    wordPoints (A.frm F) d.val=(wordPoints F d.val).map A.pt :=
  chart_wordPoints A F d.val

theorem localBase_pose {n p h a ah : Nat} (hs : step (timerInitialGeometry n) p h=some (a,ah)) :
    let F:=localBase (periodicAtlas n) p h
    gramValid F=true ∧ det F=Phi.one ∧ FramePose n F p h := by
  obtain ⟨hp,hh,ha,hah⟩:=periodic_step_bounds hs
  let j : Fin 4:=⟨h,hh⟩
  let F:=localBase (periodicAtlas n) p h
  have he : F=compose (pFrames n)[p]! (rotationFrame j) := by
    unfold F localBase;change compose (pFrames n)[p]! (rotationFrame ⟨h%4,_⟩)=_
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hh)
  have hg : gramValid F=true := by rw [he];exact HyperbolicBugma.BaseAlgebra.compose_gram _ _ (periodic_frame_gram_at hp) (rotation_good j).1
  have hd : det F=Phi.one := by rw [he,det_mul,periodic_orientation_at hp,(rotation_good j).2];decide
  have hx : (pFrames n)[p]!.c0=F.c0 := by
    rw [he]
    change _=shift (pFrames n)[p]! (rotationFrame j).c0
    rw [rotation_center]
    exact (congrArg Frame.c0 (compose_unit_right (pFrames n)[p]!)).symm
  have haC : (pFrames n)[a]!.c0=(nextFrame F 0).c0 := by
    have H:=(atlas_step_semantics (show step (atlasG (pFrames n)) p h=some (a,ah) from hs)).2.2.2.2.2
    rw [he]
    change (pFrames n)[a]!.c0=(nextFrame (compose (pFrames n)[p]! (rotationFrame j)) (0:Fin 4).val).c0
    rw [neighboring_ports_rotate (pFrames n)[p]! j (0:Fin 4)]
    change (pFrames n)[a]!.c0=(nextFrame (pFrames n)[p]! (shiftPort 0 j).val).c0
    have hJ : (shiftPort 0 j).val=h := by simp [shiftPort,j,Nat.mod_eq_of_lt hh]
    rw [hJ]
    exact H
  exact ⟨hg,hd,framePose_identify hg hd hs hx haC⟩

theorem window_localBase {kind : WindowKind} {n p h : Nat} (hg : kind.good n)
    (hp : p<(pFrames 4).size) (hc : kind.query (pFrames 4)[p]!.c0) :
    localBase (periodicAtlas n) (windowIndex kind n p) h=
      (kind.chart n).frm (localBase refAtlas p h) := by
  have hframe:=(window_index_frame hg hp hc).2
  unfold localBase
  change compose (pFrames n)[windowIndex kind n p]! _=(kind.chart n).frm (compose (pFrames 4)[p]! _)
  rw [hframe,chart_compose_right]

/-- The world points used by a reference action are transported exactly
by the same chart as the graph walk. No floating point or gauge change
is introduced; the heading number is unchanged. -/
theorem window_worldFootprint {kind : WindowKind} {n p h : Nat} (hg : kind.good n)
    (hp : p<(pFrames 4).size) (hc : kind.query (pFrames 4)[p]!.c0) (d : Fin 4) :
    wordPoints (localBase (periodicAtlas n) (windowIndex kind n p) h) d.val =
    (wordPoints (localBase refAtlas p h) d.val).map (kind.chart n).pt := by
  rw [window_localBase hg hp hc,chart_worldFootprint]

end HyperbolicBugma.GlobalTransport
