import FermiAdvance
namespace HyperbolicBugma.FermiTemplateWindow
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.RoomTransport HyperbolicBugma.CenterLattice

def closeSq (K : Int) (a b : Vec) : Prop :=
  Le (sq (dot a b)) ((Z (K*K)).mul ((dot a a).mul (dot b b)))

theorem close_symm {a b : Vec} {K : Int} (h : closeSq K a b) : closeSq K b a := by
  unfold closeSq at *
  rw [TailSeparation.dot_swap b a,pmul_comm (dot b b) (dot a a)]
  exact h

theorem close_mono {a b : Vec} {K L : Int} (ha : Future a) (hb : Future b)
    (hK : 0≤K) (hKL : K≤L) (h : closeSq K a b) : closeSq L a b := by
  unfold closeSq at *
  exact le_trans h (le_mul_right (le_z (Int.mul_self_le_mul_self hK hKL)) (nn_mul (Or.inr ha.2) (Or.inr hb.2)))

/-- The intrinsic triangle comparison loses only a fixed factor of 2.
    It is entirely within the original quadratic ring and does not
    postulate a continuum metric or a lattice covering theorem. -/
theorem close_triangle {a b c : Vec} {K L : Int}
    (ha : Future a) (hb : Future b) (hc : Future c)
    (hK : closeSq K a b) (hL : closeSq L b c) :
    closeSq (2*K*L) a c := by
  let A := dot a a
  let B := dot b b
  let C := dot c c
  let x := dot a b
  let y := dot b c
  let z := dot a c
  have hTriangle : Lt (B.mul z) ((Z 2).mul (x.mul y)) := triangle_product ha hb hc
  have hLeft := positive_mul hb.2 (future_product ha hc)
  have hRight := positive_mul (by decide : (Z 2).positive=true)
      (positive_mul (future_product ha hb) (future_product hb hc))
  have hSq := lt_le (lt_sq hTriangle hLeft (Or.inr hRight))
  rw [sq_mul,sq_mul,sq_mul,z_sq] at hSq
  change Le ((sq B).mul (sq z)) ((Z 4).mul ((sq x).mul (sq y))) at hSq
  have hx : closeSq K a b := hK
  have hy : closeSq L b c := hL
  unfold closeSq at hx hy
  have hxy := le_mul hx hy (nn_square y)
    (le_nonneg (nn_square x) hx)
  have hxy' := le_mul_left hxy (integer_nn 4 (by decide))
  change Le ((Z 4).mul ((sq x).mul (sq y))) ((Z 4).mul (((Z (K*K)).mul (A.mul B)).mul ((Z (L*L)).mul (B.mul C)))) at hxy'
  have he : (Z 4).mul (((Z (K*K)).mul (A.mul B)).mul ((Z (L*L)).mul (B.mul C))) =
      (sq B).mul ((Z ((2*K*L)*(2*K*L))).mul (A.mul C)) := by
    unfold sq
    have hZ : Z ((2*K*L)*(2*K*L))=(Z 4).mul ((Z (K*K)).mul (Z (L*L))) := by
      rw [z_mul,z_mul,show (2*K*L)*(2*K*L)=4*((K*K)*(L*L)) by rw [show (4:Int)=2*2 by decide]; ac_rfl]
    rw [hZ]
    simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he] at hxy'
  exact le_cancel_left (le_trans hSq hxy') (positive_mul hb.2 hb.2)

theorem not_close_far {a b : Vec} {K : Int} (hfar : farSq K a b) (hclose : closeSq K a b) : False := by
  unfold farSq Lt closeSq Le at *
  have hn := nn_not_negative hclose
  rw [neg_sub_swap] at hn
  rw [hfar] at hn
  contradiction


def axisOrigin : LinePoint :=
  ⟨Phi.one,Phi.zero,Phi.one,by decide,by decide,by decide⟩

def xTranslate : Nat→Vec→Vec
  | 0,v=>v
  | n+1,v=>eastBoost (xTranslate n v)

theorem east_dot (u v : Vec) : dot (eastBoost u) (eastBoost v)=dot u v := by
  unfold eastBoost dot
  apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem east_future {v : Vec} (hv : Future v) : Future (eastBoost v) := by
  have h : ((sq v.k).sub (sq v.x)).positive=true := by
    have he : (sq v.k).sub (sq v.x)=
      (dot v v).add (((⟨-1,1⟩:Phi).mul (sq v.x)).add (phi.mul (sq v.y))) := by
      unfold sq dot
      apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
    rw [he]
    exact positive_add_weak hv.2
      (nn_add (nn_mul (Or.inr (by decide)) (nn_square _))
        (nn_mul (Or.inr (by decide)) (nn_square _)))
  refine ⟨positive_mul (by decide) (positive_sum_of_sq hv.1 h),?_⟩
  rw [east_dot]
  exact hv.2

theorem translate_dot (n : Nat) (u v : Vec) :
    dot (xTranslate n u) (xTranslate n v)=dot u v := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [xTranslate,xTranslate,east_dot,ih]

theorem translate_future (n : Nat) {v : Vec} (hv : Future v) : Future (xTranslate n v) := by
  induction n with
  | zero=>exact hv
  | succ n ih=>exact east_future ih

theorem translate_close (n : Nat) {u v : Vec} {K : Int} :
    closeSq K (xTranslate n u) (xTranslate n v)↔closeSq K u v := by
  unfold closeSq
  rw [translate_dot,translate_dot,translate_dot]

theorem fermi_advance_x (t r : LinePoint) :
    fermi (advance t) r=eastBoost (fermi t r) := by
  unfold fermi advance eastBoost
  dsimp only
  apply vec_ext
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,padd_mul,pmul_add]
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,padd_mul,pmul_add]
  · rfl

theorem translate_origin_eq (n : Nat) : xTranslate n unitK=fermi (advanceN n axisOrigin) axisOrigin := by
  induction n with
  | zero=>decide
  | succ n ih=>rw [xTranslate,ih,advanceN,fermi_advance_x]

theorem translated_anchor_far (k : Nat) {K : Int} (hK : 0<K) (hk : K<(2:Int)^k) :
    farSq K unitK (xTranslate (2*k) unitK) := by
  have h:=advance_even_lower k axisOrigin (by left; rfl)
  change Le ((Z (2^k)).mul Phi.one) (advanceN (2*k) axisOrigin).c at h
  rw [pmul_one] at h
  have hh := lt_trans_le (lt_z hk) h
  have hd : dot unitK (xTranslate (2*k) unitK)=(advanceN (2*k) axisOrigin).c := by
    rw [translate_origin_eq,TailSeparation.dot_swap,dot_unitK]
    unfold fermi axisOrigin; dsimp only
    rw [pmul_one]
  have hn : dot (xTranslate (2*k) unitK) (xTranslate (2*k) unitK)=Phi.one := by
    rw [translate_dot]; decide
  have hs:=lt_sq hh (integer_pos K hK) (Or.inr (advanceN (2*k) axisOrigin).cpos)
  unfold farSq
  rw [hn,show dot unitK unitK=Phi.one by decide,pmul_one,pmul_one,hd,←z_sq]
  exact hs

/-- A remote copy of any bounded template can be ruled out by a single
    exact origin-to-origin comparison. Only finitely many neighboring
    column offsets remain to be checked, independent of strip length. -/
theorem finite_window_exclusion {u v : Vec} {C B K : Int}
    (hu : Future u) (hv : Future v)
    (hcu : closeSq C unitK u) (hcv : closeSq C unitK v)
    (hC : 0≤C) (hB : 0≤B) (hK : 4*C*C*B≤K)
    {n : Nat} (hfar : farSq K unitK (xTranslate n unitK)) :
    ¬closeSq B u (xTranslate n v) := by
  intro h
  have h1:=close_triangle unitK_future hu (translate_future n hv) hcu h
  have h2:=close_triangle unitK_future (translate_future n hv) (translate_future n unitK_future)
    h1 (close_symm ((translate_close n).mpr hcv))
  have hEq : 2*(2*C*B)*C=4*C*C*B := by rw [show (4:Int)=2*2 by decide]; ac_rfl
  rw [hEq] at h2
  have h0 : 0≤4*C*C*B := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hC) hC) hB
  exact not_close_far hfar (close_mono unitK_future (translate_future n unitK_future) h0 hK h2)

end HyperbolicBugma.FermiTemplateWindow
