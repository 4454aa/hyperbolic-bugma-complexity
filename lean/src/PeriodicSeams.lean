import PeriodicAlgebra
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry

def nonneg (a : Phi) : Prop := 0≤a.a ∧ 0≤a.b
def strictPos (a : Phi) : Prop := nonneg a ∧ (0<a.a ∨ 0<a.b)
def coeffLE (a b : Phi) : Prop := a.a≤b.a ∧ a.b≤b.b
def nonpos (a : Phi) : Prop := a.a≤0 ∧ a.b≤0

instance (a : Phi) : Decidable (nonneg a) := by unfold nonneg; infer_instance
instance (a : Phi) : Decidable (strictPos a) := by unfold strictPos; infer_instance
instance (a b : Phi) : Decidable (coeffLE a b) := by unfold coeffLE; infer_instance
instance (a : Phi) : Decidable (nonpos a) := by unfold nonpos; infer_instance

theorem pos_not_nonpos {a : Phi} (h : strictPos a) (h' : nonpos a) : False := by
  unfold strictPos nonneg nonpos at *
  omega
theorem pos_add_nonneg {a b : Phi} (h : strictPos a) (h' : nonneg b) : strictPos (a.add b) := by
  unfold strictPos nonneg at *
  simp [Phi.add] <;> omega
theorem nonneg_of_le {a b : Phi} (h : nonneg a) (h' : coeffLE a b) : nonneg b := by
  unfold nonneg coeffLE at *; omega

def seamBack (n : Nat) : Vec := iterate inverse n seam0.v
def delta (n : Nat) : Vec := Vec.sub (seamBack (n+1)) (seamBack n)
def C : Phi := ⟨120261902898007159839025047368,194587846440715063505386976064⟩

theorem delta0_recurrence : delta 2 = Vec.sub (Vec.scale C (delta 1)) (delta 0) := by native_decide

theorem delta_shift (n : Nat) : delta (n+1)=shift inverse (delta n) := by simp [delta,seamBack,iterate,shift_sub]

theorem delta_recurrence (n : Nat) : delta (n+2) = Vec.sub (Vec.scale C (delta (n+1))) (delta n) := by
  induction n with
  | zero => exact delta0_recurrence
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,delta_shift (n+2),ih,shift_sub,shift_scale,← delta_shift,← delta_shift]
    rw [show n+1+1=n+2 by omega,ih]

theorem forward_add (a b c : Vec) : forward (a.add b) c=(forward a c).add (forward b c) := by
  simp only [forward,TailSeparation.dot_add_left]
  apply phi_ext <;> simp [Phi.add,Phi.sub,Phi.zero] <;> omega
theorem forward_scale (k : Phi) (a b : Vec) : forward (Vec.scale k a) b=k.mul (forward a b) := by
  unfold forward
  rw [dot_scale_left,pmul_sub]
  apply phi_ext <;> simp [Phi.zero,Phi.sub,Phi.mul]

theorem forward_sub (a b c : Vec) : forward (Vec.sub a b) c=(forward a c).sub (forward b c) := by
  apply phi_ext <;> simp [forward,dot,Vec.sub,Phi.add,Phi.sub,Phi.mul,Phi.zero,phi,Int.sub_mul,Int.mul_sub] <;> omega

def D (x : Vec) (n : Nat) := forward (delta n) x
def B (x : Vec) (n : Nat) := forward (seamBack n) x

theorem D_rec (x : Vec) (n : Nat) : D x (n+2)=(C.mul (D x (n+1))).sub (D x n) := by
  simp only [D,delta_recurrence,forward_sub,forward_scale]

theorem B_rec (x : Vec) (n : Nat) : B x (n+1)=(B x n).add (D x n) := by
  simp only [B,D,delta,forward_sub]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem rec_mono {u v : Phi} (h : nonneg u) (h' : coeffLE u v) :
    coeffLE v ((C.mul v).sub u) := by
  have hv := nonneg_of_le h h'
  unfold nonneg coeffLE at *
  simp [C,Phi.mul,Phi.sub] <;> omega

/-- A positive backward seam coordinate with a nonnegative and growing
first increment stays strictly positive at every earlier seam. The
recurrence is exact in Z[phi], not a numerical estimate. -/
theorem backwards_positive (x : Vec) (h0 : strictPos (B x 0))
    (h1 : nonneg (D x 0)) (h2 : coeffLE (D x 0) (D x 1)) :
    ∀ n, strictPos (B x n) := by
  have hd (n : Nat) : nonneg (D x n) ∧ coeffLE (D x n) (D x (n+1)) := by
    induction n with
    | zero => exact ⟨h1,h2⟩
    | succ n ih =>
      refine ⟨nonneg_of_le ih.1 ih.2,?_⟩
      rw [show n+1+1=n+2 by omega,D_rec]
      exact rec_mono ih.1 ih.2
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [B_rec]; exact pos_add_nonneg ih (hd n).1

theorem forward_positive (x : Vec) (h0 : strictPos (B x 0))
    (h1 : nonneg (D x 0)) (h2 : coeffLE (D x 0) (D x 1)) (n : Nat) :
    strictPos (forward seam0.v (iterate frame n x)) := by
  rw [iterate_inverse]
  exact backwards_positive x h0 h1 h2 n

theorem seam1_shift : shift frame seam0.v=seam1.v := by native_decide

theorem previous_seam (n : Nat) (x : Vec) : forward seam1.v (iterate frame (n+1) x)=
    forward seam0.v (iterate frame n x) := by
  rw [← seam1_shift,iterate,shift_forward]

end HyperbolicBugma.Periodic
