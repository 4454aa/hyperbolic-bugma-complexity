import FrameUniqueness
import AddressSearch

/-! The actual move generators are positively oriented Gram frames, and
a change between two positive frame choices is precisely a cyclic
relabelling of the four neighbours. -/
namespace HyperbolicBugma.FramePorts
open HyperbolicBugma.CoefficientBound
set_option maxHeartbeats 100000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomTransport HyperbolicBugma.AddressSearch

def boost (d : Fin 4) : Frame := ⟨moveVec d.val unitK,moveVec d.val unitX,moveVec d.val unitY⟩

theorem boost_det : ∀ d : Fin 4, det (boost d)=Phi.one := by native_decide
theorem boost_gram : ∀ d : Fin 4, gramValid (boost d)=true := by native_decide
theorem origin_det : det origin=Phi.one := by native_decide
theorem origin_gram : gramValid origin=true := by native_decide

theorem gram_compose (A B : Frame) (ha : gramValid A=true) (hb : gramValid B=true) :
    gramValid (compose A B)=true := by
  obtain ⟨h00,h11,h22,h01,h02,h12⟩ := of_decide_eq_true hb
  apply decide_eq_true
  change (dot (shift A B.c0) (shift A B.c0)=Phi.one ∧
    dot (shift A B.c1) (shift A B.c1)=⟨0,-1⟩ ∧
    dot (shift A B.c2) (shift A B.c2)=⟨0,-1⟩ ∧
    dot (shift A B.c0) (shift A B.c1)=Phi.zero ∧
    dot (shift A B.c0) (shift A B.c2)=Phi.zero ∧
    dot (shift A B.c1) (shift A B.c2)=Phi.zero)
  simp only [dot_shift A _ _ ha,h00,h11,h22,h01,h02,h12,and_self]

theorem nextFrame_gram (F : Frame) (d : Fin 4) (hf : gramValid F=true) :
    gramValid (nextFrame F d.val)=true := gram_compose F (boost d) hf (boost_gram d)

theorem nextFrame_det (F : Frame) (d : Fin 4) (hf : det F=Phi.one) :
    det (nextFrame F d.val)=Phi.one := by
  change det (compose F (boost d))=_
  rw [det_mul,hf,boost_det]
  decide

theorem follow_frame_valid (F : Frame) (ds : List (Fin 4))
    (hg : gramValid F=true) (hd : det F=Phi.one) :
    gramValid (follow F ds)=true ∧ det (follow F ds)=Phi.one := by
  induction ds generalizing F with
  | nil => exact ⟨hg,hd⟩
  | cons d ds ih =>
    exact ih _ (nextFrame_gram F d hg) (nextFrame_det F d hd)

def shiftPort (i j : Fin 4) : Fin 4 := ⟨(i.val+j.val)%4,Nat.mod_lt _ (by decide)⟩

theorem rotated_neighbor : ∀ i j : Fin 4,
    shift (rotationFrame j) (moveVec i.val unitK) = moveVec (shiftPort i j).val unitK := by native_decide

theorem neighboring_ports_rotate (F : Frame) (j i : Fin 4) :
    (nextFrame (compose F (rotationFrame j)) i.val).c0 =
      (nextFrame F (shiftPort i j).val).c0 := by
  change shift (compose F (rotationFrame j)) (moveVec i.val unitK)=_
  rw [←shift_compose,rotated_neighbor]
  rfl


end HyperbolicBugma.FramePorts
