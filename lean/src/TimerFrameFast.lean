import TimerFramePose
import GaugeSweepBase
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra
set_option maxHeartbeats 1000000
attribute [local irreducible] pFrames periodicAtlas timerInitialGeometry

theorem framePose_forward {n p h a ah : Nat} {F : Frame} (P : FramePose n F p h)
    (A : FramePose n (nextFrame F 0) a ah) : step (timerInitialGeometry n) p h=some (a,ah) := by
  obtain ⟨td,hs,ht⟩:=framePose_step P (0:Fin 4) A
  have hh:=framePose_bound P
  have hd : td<4 := (periodic_step_bounds hs).2.2.2
  have he : td=ah := by simp at ht;omega
  simpa [Nat.mod_eq_of_lt hh,he] using hs

/-- Axial poseStep is the exact physical frame step when both carrier
endpoints exist. No sweep approximation is involved. -/
theorem framePose_axial_fast {n p h a ah q nh b bh : Nat} {F : Frame} (P : FramePose n F p h)
    (A : FramePose n (nextFrame F 0) a ah) (d : Fin 4) (hd : d.val%2≠1)
    (Q : FramePose n (nextFrame F d.val) q nh)
    (B : FramePose n (nextFrame (nextFrame F d.val) 0) b bh) :
    poseStep (timerInitialGeometry n) p h d.val=some (q,nh) := by
  have ha:=framePose_forward P A
  obtain ⟨td,hq,ht⟩:=framePose_step P d Q
  have hb:=framePose_forward Q B
  rw [poseStep_known ha hq,ht,hb]
  simp [hd]

end HyperbolicBugma.GlobalTransport
