import ReductionEncoding
namespace HyperbolicBugma.ReductionEncoding
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.FramePorts HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiLocalCoordinates
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem east_norm (i : Nat) : fn (eastFrame i)≤3*32^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    change fn (compose (boost 1) (eastFrame i))≤3*32^(i+1)
    have H:=compose_bound (boost 1) (eastFrame i)
    have B:2*fn (boost 1)≤32:=by decide
    calc
      _ ≤ (2*fn (boost 1))*fn (eastFrame i) := H
      _ ≤ 32*fn (eastFrame i) := Nat.mul_le_mul_right _ B
      _ ≤ 32*(3*32^i) := Nat.mul_le_mul_left _ ih
      _ = 3*32^(i+1) := by rw [Nat.pow_succ]; ac_rfl

theorem south_norm (j : Nat) : fn (southFrame j)≤3*32^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    change fn (compose (boost 2) (southFrame j))≤3*32^(j+1)
    have H:=compose_bound (boost 2) (southFrame j)
    have B:2*fn (boost 2)≤32:=by decide
    calc
      _ ≤ (2*fn (boost 2))*fn (southFrame j) := H
      _ ≤ 32*fn (southFrame j) := Nat.mul_le_mul_right _ B
      _ ≤ 32*(3*32^j) := Nat.mul_le_mul_left _ ih
      _ = 3*32^(j+1) := by rw [Nat.pow_succ]; ac_rfl

theorem macro_norm (i j : Nat) :
    fn (macroFrame i j) ≤ 18*32^(i+j) := by
  unfold macroFrame
  calc
    _ ≤ 2*fn (eastFrame i)*fn (southFrame j):=compose_bound _ _
    _ ≤ 2*(3*32^i)*(3*32^j) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (east_norm i)) (south_norm j)
    _ = 18*32^(i+j) := by rw [Nat.pow_add]; simp only [show 18=2*3*3 by decide]; ac_rfl

theorem macro_point_norm (i j : Nat) (v : Vec) (b : Nat) (h : vn v<2^b) :
    vn (shift (macroFrame i j) v)<2^(5*(i+j)+b+6) := by
  have H:=shift_bound (macroFrame i j) v
  have E:=macro_norm i j
  have h1 : vn (shift (macroFrame i j) v)≤36*32^(i+j)*vn v := by
    exact Nat.le_trans H (by simpa [←Nat.mul_assoc] using Nat.mul_le_mul_right (vn v) (Nat.mul_le_mul_left 2 E))
  have h2 : 36*32^(i+j)*vn v < 36*32^(i+j)*2^b :=
    Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have h3 : 36*32^(i+j)*2^b≤64*32^(i+j)*2^b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h4 : 64*32^(i+j)*2^b=2^(5*(i+j)+b+6) := by
    simp only [show 64=2^6 by decide,show 32=2^5 by decide,←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  omega

/-- Bound each output decimal coordinate of a fixed local template transported
to an arbitrary macro grid point. -/
theorem macro_key_bound (i j : Nat) (v : Vec) (b : Nat) (h : vn v<2^b) :
    HyperbolicBugma.InputLength.keyLength (shift (macroFrame i j) v) ≤
      6*(5*(i+j)+b+8)+5 := by
  exact keyLength_upper _ _ (macro_point_norm i j v b h)

end HyperbolicBugma.ReductionEncoding
