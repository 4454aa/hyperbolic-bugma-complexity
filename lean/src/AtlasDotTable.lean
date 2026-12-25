import AtlasReciprocal
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames

set_option maxHeartbeats 700000
set_option maxRecDepth 3000

def onestepDot : Phi := dot unitK (moveVec 0 unitK)
theorem neighbor_dot_table : ∀ d : Fin 4,dot unitK (moveVec d.val unitK)=onestepDot := by
  intro d
  have hd:=d.isLt
  have he : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  rcases he with he|he|he|he <;> rw [he] <;> rfl
theorem dot_not_self : onestepDot≠Phi.one := by intro h; have H:=congrArg Phi.a h; change (0:Int)=1 at H; omega
theorem two_port_dot_table : ∀ d e : Fin 4,d≠e →
    dot (moveVec d.val unitK) (moveVec e.val unitK)≠onestepDot := by
  intro d e hne
  have hd:=d.isLt
  have he:=e.isLt
  have Hd : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  have He : e.val=0 ∨ e.val=1 ∨ e.val=2 ∨ e.val=3 := by omega
  rcases Hd with Hd|Hd|Hd|Hd <;> rcases He with He|He|He|He <;>
    first | (exfalso; apply hne; apply Fin.ext; omega) | (intro h; rw [Hd,He] at h; have H:=congrArg Phi.a h; change (1:Int)=0 at H; omega)

end HyperbolicBugma.HaloTransport
