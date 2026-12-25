import GramInverse
import FullGeometry
import CoefficientBound

namespace HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
open HyperbolicBugma.FullGeometry HyperbolicBugma.FullState HyperbolicBugma.CoefficientBound

theorem frameOf_row_exact (F : Frame) (xs : List Frame) (i : Nat) : frameOf (getRow xs i F)=F := by
  apply frame_ext
  · rfl
  · apply vec_ext <;> apply phi_ext <;>
    simp [frameOf,getRow,neighborsOf,Vec.add,Vec.sub,Vec.scale,Phi.add,Phi.sub] <;> omega
  · apply vec_ext <;> apply phi_ext <;>
    simp [frameOf,getRow,neighborsOf,Vec.add,Vec.sub,Vec.scale,Phi.add,Phi.sub] <;> omega

def localTransform (d h : Facing) (v : Vec) : Vec :=
  let v := if (h.val+4-d.val)%4=1 then {v with y := neg v.y} else v
  rotate ((d.val+3)%4) v

def localFrame (d h : Facing) : Frame :=
  ⟨localTransform d h unitK,localTransform d h unitX,localTransform d h unitY⟩

theorem base_eq (F : Frame) (d h : Facing) : base F d h=compose F (localFrame d h) := by
  unfold base baseTransform
  simp only [frameOf_row_exact]
  rfl

theorem local_gram : ∀ d h : Facing, gramValid (localFrame d h)=true := by native_decide
theorem local_norm : ∀ d h : Facing, fn (localFrame d h)=3 := by native_decide

theorem compose_gram (F G : Frame) (hf : gramValid F=true) (hg : gramValid G=true) :
    gramValid (compose F G)=true := by
  obtain ⟨h00,h11,h22,h01,h02,h12⟩ := of_decide_eq_true hg
  apply decide_eq_true
  change (dot (shift F G.c0) (shift F G.c0)=Phi.one ∧ dot (shift F G.c1) (shift F G.c1)=⟨0,-1⟩ ∧
    dot (shift F G.c2) (shift F G.c2)=⟨0,-1⟩ ∧ dot (shift F G.c0) (shift F G.c1)=Phi.zero ∧
    dot (shift F G.c0) (shift F G.c2)=Phi.zero ∧ dot (shift F G.c1) (shift F G.c2)=Phi.zero)
  simp only [dot_shift F _ _ hf,h00,h11,h22,h01,h02,h12,and_self]

theorem baseGram (F : Frame) (d h : Facing) (hf : gramValid F=true) :
    gramValid (base F d h)=true := by
  rw [base_eq]
  exact compose_gram F _ hf (local_gram d h)

theorem compose_bound (F G : Frame) : fn (compose F G)≤2*fn F*fn G := by
  have H0 := shift_bound F G.c0
  have H1 := shift_bound F G.c1
  have H2 := shift_bound F G.c2
  change vn (shift F G.c0)+vn (shift F G.c1)+vn (shift F G.c2)≤2*fn F*(vn G.c0+vn G.c1+vn G.c2)
  simp only [Nat.mul_add]
  omega

theorem base_bound (F : Frame) (d h : Facing) : fn (base F d h)≤6*fn F := by
  rw [base_eq]
  have H := compose_bound F (localFrame d h)
  rw [local_norm] at H
  have he : 2*fn F*3=6*fn F := by
    rw [Nat.mul_comm _ 3,←Nat.mul_assoc]
  simpa [he] using H

end HyperbolicBugma.BaseAlgebra
