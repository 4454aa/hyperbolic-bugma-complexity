import FullGeometry
import PeriodicAlgebra

/-! Integer coefficient growth under exact Lorentz steps. Every multiplication
by one of the four fixed neighbor matrices increases total integer magnitude
by at most 18. Thus O(B+N) successive local steps require O(B+N) bits rather
than a floating-point disk of exponential radius. -/
namespace HyperbolicBugma.CoefficientBound
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic

def pn (p : Phi) : Nat := p.a.natAbs+p.b.natAbs
def vn (v : Vec) : Nat := pn v.k+pn v.x+pn v.y
def fn (f : Frame) : Nat := vn f.c0+vn f.c1+vn f.c2

theorem pn_add (a b : Phi) : pn (a.add b)≤pn a+pn b := by
  unfold pn Phi.add
  simp only
  have h1 := Int.natAbs_add_le a.a b.a
  have h2 := Int.natAbs_add_le a.b b.b
  omega

theorem pn_sub (a b : Phi) : pn (a.sub b)≤pn a+pn b := by
  unfold pn Phi.sub
  simp only
  have h1 := Int.natAbs_sub_le a.a b.a
  have h2 := Int.natAbs_sub_le a.b b.b
  omega

theorem pn_mul (a b : Phi) : pn (a.mul b)≤2*pn a*pn b := by
  unfold pn Phi.mul
  simp only
  have h1 := Int.natAbs_add_le (a.a*b.a) (a.b*b.b)
  have h2 := Int.natAbs_add_le (a.a*b.b+a.b*b.a) (a.b*b.b)
  have h3 := Int.natAbs_add_le (a.a*b.b) (a.b*b.a)
  simp only [Int.natAbs_mul] at h1 h2 h3
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  omega

theorem vn_add (a b : Vec) : vn (a.add b)≤vn a+vn b := by
  unfold vn Vec.add
  simp only
  have h1 := pn_add a.k b.k
  have h2 := pn_add a.x b.x
  have h3 := pn_add a.y b.y
  omega

theorem vn_scale (a : Phi) (v : Vec) : vn (Vec.scale a v)≤2*pn a*vn v := by
  unfold vn Vec.scale
  simp only
  have h1 := pn_mul a v.k
  have h2 := pn_mul a v.x
  have h3 := pn_mul a v.y
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem shift_bound (F : Frame) (v : Vec) : vn (shift F v)≤2*fn F*vn v := by
  unfold shift
  have h1 := vn_add ((Vec.scale v.k F.c0).add (Vec.scale v.x F.c1)) (Vec.scale v.y F.c2)
  have h2 := vn_add (Vec.scale v.k F.c0) (Vec.scale v.x F.c1)
  have h3 := vn_scale v.k F.c0
  have h4 := vn_scale v.x F.c1
  have h5 := vn_scale v.y F.c2
  have hk := Nat.mul_le_mul_left (2*pn v.k) (show vn F.c0≤fn F by unfold fn; omega)
  have hx := Nat.mul_le_mul_left (2*pn v.x) (show vn F.c1≤fn F by unfold fn; omega)
  have hy := Nat.mul_le_mul_left (2*pn v.y) (show vn F.c2≤fn F by unfold fn; omega)
  have ht : 2*pn v.k*fn F+2*pn v.x*fn F+2*pn v.y*fn F = 2*fn F*vn v := by
    unfold vn
    rw [Nat.mul_add,Nat.mul_add]
    ac_rfl
  omega

private theorem fixedBoostNorm : ∀ d : Fin 4,
  vn (moveVec d.val unitK)≤2 ∧ vn (moveVec d.val unitX)≤2 ∧ vn (moveVec d.val unitY)≤2 := by decide

theorem step_growth (F : Frame) (d : Nat) (hd : d<4) :
    fn (nextFrame F d)≤12*fn F := by
  have ⟨hk,hx,hy⟩ := fixedBoostNorm ⟨d,hd⟩
  have a := shift_bound F (moveVec d unitK)
  have b := shift_bound F (moveVec d unitX)
  have c := shift_bound F (moveVec d unitY)
  have ak := Nat.mul_le_mul_left (2*fn F) hk
  have bx := Nat.mul_le_mul_left (2*fn F) hx
  have cy := Nat.mul_le_mul_left (2*fn F) hy
  unfold fn nextFrame at *
  simp at *
  omega

def follow (F : Frame) : List (Fin 4) → Frame
  | [] => F
  | d::ds => follow (nextFrame F d.val) ds

theorem follow_growth (F : Frame) (ds : List (Fin 4)) :
    fn (follow F ds)≤12^ds.length*fn F := by
  induction ds generalizing F with
  | nil => simp [follow]
  | cons d ds ih =>
    simp only [follow,List.length_cons]
    calc
      fn (follow (nextFrame F d.val) ds) ≤ 12^ds.length*fn (nextFrame F d.val) := ih _
      _ ≤ 12^ds.length*(12*fn F) := Nat.mul_le_mul_left _ (step_growth F _ d.isLt)
      _ = 12^(ds.length+1)*fn F := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem origin_norm : fn origin=3 := by decide

theorem follow_binary_growth (ds : List (Fin 4)) :
    fn (follow origin ds) < 2^(4*ds.length+2) := by
  have h := follow_growth origin ds
  rw [origin_norm] at h
  have H : 12^ds.length≤(2^4)^ds.length := Nat.pow_le_pow_left (by decide) _
  have H' := Nat.mul_le_mul_right 3 H
  have hp : 0<(2^4)^ds.length := Nat.pow_pos (by decide)
  have H'' : (2^4)^ds.length*3 < (2^4)^ds.length*4 := by omega
  have g : (2^4)^ds.length*4=2^(4*ds.length+2) := by
    rw [←Nat.pow_mul]
    change 2^(4*ds.length)*2^2=2^(4*ds.length+2)
    exact (Nat.pow_add 2 _ _).symm
  omega

end HyperbolicBugma.CoefficientBound
