import WireCertificateDirect
import ExtendedAllowed
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Precompute the fixed giant integer seam vectors once. For the
second reference slab, transfer every linear functional to x, rather
than first forming the entire inverse-shifted x for each test. -/
def fastB0 := seamBack 0
def fastD0 := delta 0
def fastD1 := delta 1
def fastB0After := shift frame fastB0
def fastD0After := shift frame fastD0
def fastD1After := shift frame fastD1
def fastSeam1After := shift frame seam1.v

def fastGrows (x : Vec) : Prop :=
  strictPos (forward fastB0 x) ∧ nonneg (forward fastD0 x) ∧
    coeffLE (forward fastD0 x) (forward fastD1 x)
def fastGrowsAfter (x : Vec) : Prop :=
  strictPos (forward fastB0After x) ∧ nonneg (forward fastD0After x) ∧
    coeffLE (forward fastD0After x) (forward fastD1After x)
instance (x : Vec) : Decidable (fastGrows x) := by unfold fastGrows; infer_instance
instance (x : Vec) : Decidable (fastGrowsAfter x) := by unfold fastGrowsAfter; infer_instance

def fastMiddle (x : Vec) : Prop := fastGrows x ∧ nonpos (forward seam1.v x)
def fastMiddleAfter (x : Vec) : Prop := fastGrowsAfter x ∧ nonpos (forward fastSeam1After x)
def fastLastAfter (x : Vec) : Prop := fastGrowsAfter x ∧ strictPos (forward fastSeam1After x)
instance (x : Vec) : Decidable (fastMiddle x) := by unfold fastMiddle; infer_instance
instance (x : Vec) : Decidable (fastMiddleAfter x) := by unfold fastMiddleAfter; infer_instance
instance (x : Vec) : Decidable (fastLastAfter x) := by unfold fastLastAfter; infer_instance

theorem fast_shift_forward (a x : Vec) : forward (shift frame a) x=forward a (shift inverse x) := by
  have h:=shift_forward a (shift inverse x)
  simpa only [shift_inverse_r] using h

theorem fast_middle_eq (x : Vec) : fastMiddle x=middleZone x := rfl
theorem fast_middle_after_eq (x : Vec) : fastMiddleAfter x=middleZone (shift inverse x) := by
  unfold fastMiddleAfter fastGrowsAfter fastB0After fastD0After fastD1After fastSeam1After middleZone grows B D fastB0 fastD0 fastD1
  simp only [fast_shift_forward]
theorem fast_last_after_eq (x : Vec) : fastLastAfter x=lastZone (shift inverse x) := by
  unfold fastLastAfter fastGrowsAfter fastB0After fastD0After fastD1After fastSeam1After lastZone grows B D fastB0 fastD0 fastD1
  simp only [fast_shift_forward]

def fastWordAllowed (gi : Nat) (x : Vec) : Bool :=
  if gi==6 then decide (fastMiddle x)
  else
    let group:=groups[gi]!
    if group.foldl min 32 / 8=0 then decide (nonpos (forward seam0.v x) ∨ fastMiddle x)
    else if group.foldl max 0 / 8=3 then decide (fastMiddleAfter x ∨ fastLastAfter x)
    else decide (fastMiddle x ∨ fastMiddleAfter x)

theorem fast_word_allowed_eq (gi : Nat) (x : Vec) : fastWordAllowed gi x=wordAllowed gi x := by
  unfold fastWordAllowed wordAllowed
  simp only [fast_middle_eq,fast_middle_after_eq,fast_last_after_eq,windowQuery,firstQuery,middleQuery,lastQuery]

end HyperbolicBugma.GlobalTransport
