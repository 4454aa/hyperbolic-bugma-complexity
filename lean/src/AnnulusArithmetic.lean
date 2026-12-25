import Std

namespace HyperbolicBugma.AnnulusArithmetic

/-- Lifted angular interpolation without dividing by the positive width.
    All quantities are integer-scaled; the same calculation works for
    rational angular/radial samples after clearing denominators. -/
def angle (W s a b : Int) : Int := (W-s)*a+s*b

theorem simultaneous_gap {W s a a' b b' g : Int}
    (hs : 0≤s) (hW : s≤W) (ha : g≤a'-a) (hb : g≤b'-b) :
    W*g≤angle W s a' b'-angle W s a b := by
  have h1 := Int.mul_le_mul_of_nonneg_left ha (show 0≤W-s by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hb hs
  unfold angle
  simp only [Int.mul_sub,Int.sub_mul] at h1 h2 ⊢
  omega

/-- Both circular gaps, including the wraparound gap, are preserved.
    Here C is one complete revolution in the lifted-angle units. -/
theorem circular_gap {W s a a' b b' g C : Int}
    (hs : 0≤s) (hW : s≤W)
    (h1 : g≤a'-a) (h2 : g≤b'-b)
    (h3 : g≤a+C-a') (h4 : g≤b+C-b') :
    W*g≤angle W s a' b'-angle W s a b ∧
    W*g≤angle W s a b+W*C-angle W s a' b' := by
  refine ⟨simultaneous_gap hs hW h1 h2,?_⟩
  have h := simultaneous_gap (W:=W) (s:=s) (a:=a') (a':=a+C)
    (b:=b') (b':=b+C) hs hW h3 h4
  unfold angle at *
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul] at h ⊢
  omega

theorem angular_change_ordered {W s t a b d M : Int}
    (hst : s≤t) (hd : t-s≤d)
    (hM : 0≤M) (hb1 : -M≤b-a) (hb2 : b-a≤M) :
    -(d*M)≤angle W t a b-angle W s a b ∧
    angle W t a b-angle W s a b≤d*M := by
  have hts : 0≤t-s := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hb1 hts
  have h2 := Int.mul_le_mul_of_nonneg_left hb2 hts
  have hd' := Int.mul_le_mul_of_nonneg_right hd hM
  unfold angle
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_neg] at h1 h2 hd' ⊢
  omega

theorem angular_change {W s t a b d M : Int}
    (hd1 : t-s≤d) (hd2 : s-t≤d)
    (hM : 0≤M) (hb1 : -M≤b-a) (hb2 : b-a≤M) :
    -(d*M)≤angle W t a b-angle W s a b ∧
    angle W t a b-angle W s a b≤d*M := by
  by_cases h : s≤t
  · exact angular_change_ordered h hd1 hM hb1 hb2
  · have h' := angular_change_ordered (W:=W) (a:=a) (b:=b)
      (show t≤s by omega) hd2 hM hb1 hb2
    omega

/-- At differing radial parameters, the cyclic lower bounds lose at most
    d times the maximum angular displacement. -/
theorem asynchronous_circular_gap {W s t a a' b b' g C d M : Int}
    (hs : 0≤s) (hW : s≤W)
    (h1 : g≤a'-a) (h2 : g≤b'-b)
    (h3 : g≤a+C-a') (h4 : g≤b+C-b')
    (hd1 : t-s≤d) (hd2 : s-t≤d)
    (hM : 0≤M) (hb1 : -M≤b'-a') (hb2 : b'-a'≤M) :
    W*g-d*M≤angle W t a' b'-angle W s a b ∧
    W*g-d*M≤angle W s a b+W*C-angle W t a' b' := by
  have h := circular_gap hs hW h1 h2 h3 h4
  have hz := angular_change (W:=W) hd1 hd2 hM hb1 hb2
  omega

/-- In units delta=2^-48, an angular displacement <4*pi is bounded
    by 2^52. The width W=2^56 D leaves more than two delta units out
    of an initial 3-delta same-radius gap. -/
theorem margin_for_constants (D : Int) (hD : 0<D) :
    (2^56*D)*3-D*2^52 > (2^56*D)*2 := by
  omega

/-- The conservatively chosen geometric search parameters leave a
    substantial strictly positive margin after rounding and thickening. -/
theorem discretization_margin {d e f r s : Int}
    (hd : d≥40) (he : e≤4) (hf : f≤4) (hr : r≤2) (hs : s≤2) :
    d-e-f-r-s>20 := by omega

/-- Normalize distances by t for the radial separation budget. -/
theorem radial_margin : (40:Int)-9>20 ∧ (1024:Int)-5>129 ∧
    (1024:Int)-2*40>129 := by decide

/-- Different columns, whose center coordinates are i*M, remain
    linearly separated even after the largest possible box width. -/
theorem horizontal_bands {i j M L x y : Int}
    (hi : i<j) (hm : 0≤M)
    (hx : x≤i*M+L) (hy : j*M-L≤y) :
    M-2*L≤y-x := by
  have h := Int.mul_le_mul_of_nonneg_right (show i+1≤j by omega) hm
  rw [Int.add_mul,Int.one_mul] at h
  omega

/-- A large exact integer check of the slack from the hyperbolic
    cosine estimate: the exponential lower bound dominates the required
    distance even with the crude trigonometric constants in the proof. -/
theorem exponential_slack : (72:Nat)*2^96 < 2^1848 := by native_decide

end HyperbolicBugma.AnnulusArithmetic
