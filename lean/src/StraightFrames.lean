import FramePortCore
import StraightGrowth
import FullGeometry

namespace HyperbolicBugma.StraightFrames
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic HyperbolicBugma.FramePorts
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse HyperbolicBugma.SweepBound
open HyperbolicBugma.StraightGrowth

theorem north_boost_literal : boost 0 =
    (⟨⟨phi,Phi.zero,⟨-1,0⟩⟩,unitX,⟨⟨0,-1⟩,Phi.zero,phi⟩⟩ : Frame) := by decide

theorem north_boost_action (v : Vec) : shift (boost 0) v =
    ⟨phi.mul (v.k.sub v.y),v.x,(phi.mul v.y).sub v.k⟩ := by
  rw [north_boost_literal]
  apply vec_ext <;> apply phi_ext <;>
  simp [shift,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.sub,phi,Phi.zero,Phi.one,unitX,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul] <;> omega

theorem initial_step (n : Nat) : initial (n+1)=shift (boost 0) (initial n) := by
  rw [north_boost_action]
  rfl

theorem rot_unit : ∀ d : Fin 4, shift (rotationFrame d) unitK=unitK := by native_decide

theorem boost_rot_commute : ∀ d : Fin 4,
    compose (boost d) (rotationFrame d)=compose (rotationFrame d) (boost 0) := by native_decide

theorem rotation_product : ∀ i j : Fin 4,
    compose (rotationFrame i) (rotationFrame j)=rotationFrame (shiftPort j i) := by native_decide

theorem iterate_rotated (d : Fin 4) (n : Nat) :
    iterate (boost d) n unitK=shift (rotationFrame d) (initial n) := by
  induction n with
  | zero => exact (rot_unit d).symm
  | succ n ih =>
    rw [iterate,ih,initial_step,shift_compose,shift_compose,boost_rot_commute]

def straightCenter (F : Frame) (d : Fin 4) (n : Nat) : Vec :=
  shift F (iterate (boost d) n unitK)

theorem straight_zero (F : Frame) (d : Fin 4) : straightCenter F d 0=F.c0 := by
  exact congrArg Frame.c0 (compose_unit_right F)

theorem straight_succ (F : Frame) (d : Fin 4) (n : Nat) :
    straightCenter F d (n+1)=straightCenter (nextFrame F d.val) d n := by
  unfold straightCenter
  rw [iterate,shift_compose]
  rfl

theorem straight_one (F : Frame) (d : Fin 4) : straightCenter F d 1=(nextFrame F d.val).c0 := by
  rw [straight_succ,straight_zero]

theorem straight_rotate (F : Frame) (j d : Fin 4) (k : Nat) :
    straightCenter (compose F (rotationFrame j)) d k=straightCenter F (shiftPort d j) k := by
  unfold straightCenter
  rw [iterate_rotated d,iterate_rotated (shiftPort d j)]
  rw [←shift_compose F (rotationFrame j) (shift (rotationFrame d) (initial k))]
  rw [shift_compose (rotationFrame j) (rotationFrame d),rotation_product]

theorem rotation_gram : ∀ d : Fin 4, gramValid (rotationFrame d)=true := by native_decide

theorem straight_unique (F : Frame) (hg : gramValid F=true) (d : Fin 4) {a b : Nat}
    (h : straightCenter F d a=straightCenter F d b) : a=b := by
  unfold straightCenter at h
  rw [iterate_rotated,iterate_rotated] at h
  have H := congrArg (inverseShift F) h
  rw [inverseShift_shift_general F _ hg,inverseShift_shift_general F _ hg] at H
  have H' := congrArg (inverseShift (rotationFrame d)) H
  rw [inverseShift_shift_general _ _ (rotation_gram d),inverseShift_shift_general _ _ (rotation_gram d)] at H'
  exact north_centers_injective H'

def opposite (d : Fin 4) : Fin 4 := ⟨(d.val+2)%4,Nat.mod_lt _ (by decide)⟩

theorem boost_back : ∀ d : Fin 4, shift (boost d) (moveVec (opposite d).val unitK)=unitK := by native_decide

theorem next_back (F : Frame) (d : Fin 4) :
    (nextFrame (nextFrame F d.val) (opposite d).val).c0=F.c0 := by
  change shift (compose F (boost d)) (moveVec (opposite d).val unitK)=_
  rw [←shift_compose,boost_back]
  exact congrArg Frame.c0 (compose_unit_right F)

theorem opposite_shift : ∀ d j : Fin 4, shiftPort (opposite d) j=opposite (shiftPort d j) := by decide
theorem opposite_twice : ∀ d : Fin 4, opposite (opposite d)=d := by decide

end HyperbolicBugma.StraightFrames
