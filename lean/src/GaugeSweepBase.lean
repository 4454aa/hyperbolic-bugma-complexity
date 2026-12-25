import GaugeDirections
import BaseAlgebra
import RaySteps
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.FullState HyperbolicBugma.CanonicalFrame
set_option maxHeartbeats 0

def gaugeFace (j : Fin 4) (rev : Bool) (d : Facing) : Facing :=
  ⟨inverseGauge j rev d.val,inverseGauge_lt j rev d.val⟩

/-- The canonical sweep chart has the same ordered axes even if the
board's orientation is reversed: both the movement and the initial
facing direction are transformed. -/
theorem gauge_local_frame : ∀ j : Fin 4, ∀ rev : Bool, ∀ d h : Facing,
    (h.val+d.val)%2=1 →
    compose (dihedralFrame j rev) (localFrame (gaugeFace j rev d) (gaugeFace j rev h)) =
      localFrame d h := by native_decide

theorem localTransform_action (d h : Facing) (v : Vec) : shift (localFrame d h) v=localTransform d h v := by
  have h0 : (0 : Fin 4).val=0 := rfl
  have h1 : (1 : Fin 4).val=1 := rfl
  have h2 : (2 : Fin 4).val=2 := rfl
  have h3 : (3 : Fin 4).val=3 := rfl
  rcases v with ⟨k,x,y⟩
  rcases k with ⟨ka,kb⟩
  rcases x with ⟨xa,xb⟩
  rcases y with ⟨ya,yb⟩
  rcases port_cases d with e|e|e|e <;> subst d <;>
    rcases port_cases h with e|e|e|e <;> subst h <;>
    apply vec_ext <;> apply phi_ext <;>
    simp [localFrame,localTransform,h0,h1,h2,h3,shift,rotate,rotateOnce,unitK,unitX,unitY,neg,Phi.zero,Phi.one,Vec.add,Vec.scale,Phi.mul,Phi.add] <;> omega

theorem baseTransform_frame (r : Row) (d h : Facing) (v : Vec) :
    baseTransform r d.val h.val v = shift (compose (frameOf r) (localFrame d h)) v := by
  rw [←shift_compose,localTransform_action]
  rfl

theorem gauge_sweep_base (F H : Frame) (r r' : Row) (j : Fin 4) (rev : Bool) (d h : Facing)
    (hsrc : frameOf r=H) (htgt : frameOf r'=compose (compose F H) (dihedralFrame j rev))
    (hodd : (h.val+d.val)%2=1) (v : Vec) :
    baseTransform r' (inverseGauge j rev d.val) (inverseGauge j rev h.val) v =
      shift F (baseTransform r d.val h.val v) := by
  change baseTransform r' (gaugeFace j rev d).val (gaugeFace j rev h).val v=_
  rw [baseTransform_frame,baseTransform_frame,hsrc,htgt,compose_assoc,gauge_local_frame j rev d h hodd,compose_assoc,←shift_compose]

end HyperbolicBugma.GlobalGeometry
