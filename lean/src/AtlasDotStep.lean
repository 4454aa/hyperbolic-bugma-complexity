import AtlasDotTable
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.FramePorts HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem atlas_step_geom_dot {fs : Array Frame} {p d q td : Nat}
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (hs : step (atlasG fs) p d=some (q,td)) :
    dot fs[p]!.c0 fs[q]!.c0=onestepDot := by
  obtain ⟨hp,hd,_,_,_,hc⟩:=atlas_step_semantics hs
  rw [hc]
  rw [←show shift fs[p]! unitK=fs[p]!.c0 from congrArg Frame.c0 (compose_unit_right fs[p]!)]
  change dot (shift fs[p]! unitK) (shift fs[p]! (moveVec d unitK))=onestepDot
  rw [dot_shift _ _ _ (hg _ hp)]
  exact neighbor_dot_table ⟨d,hd⟩
end HyperbolicBugma.HaloTransport
