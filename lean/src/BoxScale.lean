import BoxSeparation
namespace HyperbolicBugma.BoxSeparation
open HyperbolicBugma.Physical

def Q (Y : Int) : Int := Y*Y*Y*Y
def scale (Y : Int) (j : Nat) : Int := Q Y ^ j
def maxHeight (Y : Int) (h : Nat) : Int := scale Y h*Y
def spacing (Y : Int) (h : Nat) : Int := 10*scale Y h*Y*Y*Y

theorem q_pos {Y : Int} (hY : 1≤Y) : 1≤Q Y := by
  have h1 := Int.mul_le_mul_of_nonneg_right hY (show 0≤Y by omega)
  simp only [Int.one_mul] at h1
  have h2 := Int.mul_le_mul_of_nonneg_right (show 1≤Y*Y by omega) (show 0≤Y by omega)
  simp only [Int.one_mul] at h2
  have h3 := Int.mul_le_mul_of_nonneg_right (show 1≤Y*Y*Y by omega) (show 0≤Y by omega)
  simp only [Int.one_mul] at h3
  unfold Q
  omega

theorem scale_pos {Y : Int} (hY : 1≤Y) (j : Nat) : 1≤scale Y j := by
  induction j with
  | zero=>simp [scale]
  | succ j ih =>
    have hq := q_pos hY
    have h := Int.mul_le_mul_of_nonneg_right ih (show 0≤Q Y by omega)
    simp only [Int.one_mul] at h
    unfold scale at *
    rw [Int.pow_succ]
    omega

theorem scale_step {Y : Int} (hY : 1≤Y) (i : Nat) :
    scale Y i≤scale Y (i+1) := by
  have hq:=q_pos hY
  have hs:=scale_pos hY i
  have hm := Int.mul_le_mul_of_nonneg_left hq (show 0≤scale Y i by omega)
  simpa only [Int.mul_one,scale,Int.pow_succ] using hm

theorem scale_monotone {Y : Int} (hY : 1≤Y) {i j : Nat} (hij : i≤j) :
    scale Y i≤scale Y j := by
  induction hij with
  | refl=>exact Int.le_refl _
  | step h ih=>exact Int.le_trans ih (scale_step hY _)

theorem strict_scale {Y : Int} (hY : 1≤Y) {i j : Nat} (hij : i<j) :
    scale Y i*(Y*Y*Y*Y)≤scale Y j := by
  have h:=scale_monotone hY (show i+1≤j by omega)
  simpa only [scale,Q,Int.pow_succ] using h

theorem spacing_enough {Y : Int} (hY : 1≤Y) (h : Nat) :
    (Y*Y)*maxHeight Y h≤spacing Y h-2*maxHeight Y h := by
  have hs:=scale_pos hY h
  have hH:0≤maxHeight Y h := by unfold maxHeight; exact Int.mul_nonneg (by omega) (by omega)
  have hsq:=Int.mul_le_mul_of_nonneg_right hY (show 0≤Y by omega)
  simp only [Int.one_mul] at hsq
  have hm := Int.mul_le_mul_of_nonneg_right (show 1≤Y*Y by omega) hH
  simp only [Int.one_mul] at hm
  have he : spacing Y h=10*((Y*Y)*maxHeight Y h) := by unfold spacing maxHeight; ac_rfl
  rw [he]
  omega

theorem spacing_nonnegative {Y : Int} (hY : 1≤Y) (h : Nat) : 0≤spacing Y h := by
  have hs:=scale_pos hY h
  unfold spacing
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (by omega)) (by omega)

theorem actual_scales_nonincident {Y : Int} (hY : 1≤Y) (hB : 4*(2^80)≤Y*Y)
    (h : Nat) {a b : Item} {p q : Point} (hab : ¬incident a b)
    (ha : Band (scale Y) Y (maxHeight Y h) (spacing Y h) a p)
    (hb : Band (scale Y) Y (maxHeight Y h) (spacing Y h) b q) :
    FarAbove (2^80) p q :=
  nonincident_far (by omega) (by decide) hB (spacing_nonnegative hY h) (spacing_enough hY h)
    (fun _ _ hij=>strict_scale hY hij) hab ha hb

end HyperbolicBugma.BoxSeparation
