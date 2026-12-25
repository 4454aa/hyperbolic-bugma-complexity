import GramMatrix
namespace HyperbolicBugma.GramInverse
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.SweepBound HyperbolicBugma.RoomSweep
def invFrame (A : Frame) : Frame :=
  ⟨inverseShift A unitFrame.c0,inverseShift A unitFrame.c1,inverseShift A unitFrame.c2⟩

theorem invFrame_action (A : Frame) (v : Vec) : shift (invFrame A) v=inverseShift A v := by
  apply vec_ext <;> apply phi_ext <;>
  simp [invFrame,inverseShift,unitFrame,shift,dot,Vec.scale,Vec.add,phi,Phi.mul,Phi.one,Phi.zero,Phi.sub,Phi.add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.neg_mul,Int.mul_neg] <;> omega

theorem compose_unit_left (A : Frame) : compose unitFrame A=A := by
  apply frame_ext <;> simp [compose,shift_unit]
theorem compose_unit_right (A : Frame) : compose A unitFrame=A := by
  apply frame_ext <;> apply vec_ext <;> simp [compose,unitFrame,shift,Vec.scale,Vec.add,Phi.mul,Phi.add,Phi.one,Phi.zero]
theorem compose_assoc (A B C : Frame) : compose (compose A B) C=compose A (compose B C) := by
  apply frame_ext <;> simp [compose,shift_compose]

theorem invFrame_left (A : Frame) (hg : gramValid A=true) :
    compose (invFrame A) A=unitFrame := by
  apply frame_ext
  · change shift (invFrame A) A.c0=unitFrame.c0
    rw [←show shift A unitFrame.c0=A.c0 from congrArg Frame.c0 (compose_unit_right A)]
    rw [invFrame_action,inverseShift_shift_general A _ hg]
  · change shift (invFrame A) A.c1=unitFrame.c1
    rw [←show shift A unitFrame.c1=A.c1 from congrArg Frame.c1 (compose_unit_right A)]
    rw [invFrame_action,inverseShift_shift_general A _ hg]
  · change shift (invFrame A) A.c2=unitFrame.c2
    rw [←show shift A unitFrame.c2=A.c2 from congrArg Frame.c2 (compose_unit_right A)]
    rw [invFrame_action,inverseShift_shift_general A _ hg]

theorem invFrame_right (A : Frame) (hg : gramValid A=true) :
    compose A (invFrame A)=unitFrame := by
  have hl := invFrame_left A hg
  have hd : (det (invFrame A)).mul (det A)=Phi.one := by
    rw [←det_mul,hl,det_unit]
  let R := scaleFrame (det (invFrame A)) (adj A)
  have hr : compose A R=unitFrame := by
    unfold R
    rw [scale_compose,adj_right,scaleFrame_assoc,hd,scaleFrame_one]
  have he : invFrame A=R := by
    calc
      invFrame A = compose (invFrame A) unitFrame := (compose_unit_right _).symm
      _ = compose (invFrame A) (compose A R) := by rw [hr]
      _ = compose (compose (invFrame A) A) R := (compose_assoc ..).symm
      _ = R := by rw [hl,compose_unit_left]
  rw [he,hr]

theorem inverseShift_right (A : Frame) (v : Vec) (hg : gramValid A=true) :
    shift A (inverseShift A v)=v := by
  rw [←invFrame_action,shift_compose,invFrame_right A hg,shift_unit]

end HyperbolicBugma.GramInverse
