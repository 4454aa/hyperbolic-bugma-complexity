import LorentzCone

namespace HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.FieldMin

def Z (n : Int) : Phi := ⟨n,0⟩
theorem integer_pos (a : Int) (ha : 0<a) : (Z a).positive=true := by
  simp [Z,Phi.positive,show 0≤2*a by omega,show 0<2*a by omega]
theorem integer_nn (a : Int) (ha : 0≤a) : NN (Z a) := by
  by_cases h : a=0
  · subst a; left; rfl
  · exact Or.inr (integer_pos _ (by omega))

def Le (a b : Phi) : Prop := NN (b.sub a)
def Lt (a b : Phi) : Prop := (b.sub a).positive=true

theorem z_add (a b : Int) : (Z a).add (Z b)=Z (a+b) := by rfl
theorem z_sub (a b : Int) : (Z a).sub (Z b)=Z (a-b) := by rfl
theorem z_mul (a b : Int) : (Z a).mul (Z b)=Z (a*b) := by simp [Z,Phi.mul]
theorem z_neg (a : Int) : pneg (Z a)=Z (-a) := by simp [pneg,Z,Phi.zero,Phi.sub]
theorem z_sq (a : Int) : sq (Z a)=Z (a*a) := z_mul a a

theorem le_z {a b : Int} (h : a≤b) : Le (Z a) (Z b) := by
  unfold Le; rw [z_sub]; exact integer_nn _ (by omega)
theorem lt_z {a b : Int} (h : a<b) : Lt (Z a) (Z b) := by
  unfold Lt; rw [z_sub]; exact integer_pos _ (by omega)

theorem le_refl (a : Phi) : Le a a := compare_refl _
theorem le_trans {a b c : Phi} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  compare_trans h2 h1
theorem lt_le {a b : Phi} (h : Lt a b) : Le a b := Or.inr h

theorem lt_trans_le {a b c : Phi} (h : Lt a b) (hh : Le b c) : Lt a c := by
  unfold Lt Le at *
  have hp:=positive_add_weak h hh
  rw [padd_comm,sub_add_sub] at hp
  exact hp
theorem le_trans_lt {a b c : Phi} (h : Le a b) (hh : Lt b c) : Lt a c := by
  unfold Lt Le at *
  have hp:=positive_add_weak hh h
  rwa [sub_add_sub] at hp

theorem le_mul_right {a b c : Phi} (h : Le a b) (hc : NN c) : Le (a.mul c) (b.mul c) := by
  unfold Le at *
  rw [←psub_mul]
  exact nn_mul h hc

theorem le_mul_left {a b c : Phi} (h : Le a b) (hc : NN c) : Le (c.mul a) (c.mul b) := by
  rw [pmul_comm c a,pmul_comm c b]
  exact le_mul_right h hc

theorem lt_mul_right {a b c : Phi} (h : Lt a b) (hc : c.positive=true) : Lt (a.mul c) (b.mul c) := by
  unfold Lt at *
  rw [←psub_mul]
  exact positive_mul h hc

theorem lt_mul_left {a b c : Phi} (h : Lt a b) (hc : c.positive=true) : Lt (c.mul a) (c.mul b) := by
  rw [pmul_comm c a,pmul_comm c b]
  exact lt_mul_right h hc

theorem le_mul {a b c d : Phi} (h1 : Le a b) (h2 : Le c d) (hc : NN c) (hb : NN b) :
    Le (a.mul c) (b.mul d) :=
  le_trans (le_mul_right h1 hc) (le_mul_left h2 hb)

theorem lt_mul {a b c d : Phi} (h1 : Lt a b) (h2 : Le c d) (hc : c.positive=true) (hb : NN b) :
    Lt (a.mul c) (b.mul d) :=
  lt_trans_le (lt_mul_right h1 hc) (le_mul_left h2 hb)

theorem lt_add_right {a b c : Phi} (h : Lt a b) : Lt (a.add c) (b.add c) := by
  unfold Lt at *
  have he : (b.add c).sub (a.add c)=b.sub a := by apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rwa [he]
theorem le_add_right {a b c : Phi} (h : Le a b) : Le (a.add c) (b.add c) := by
  unfold Le at *
  have he : (b.add c).sub (a.add c)=b.sub a := by apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rwa [he]
theorem le_add_left {a b c : Phi} (h : Le a b) : Le (c.add a) (c.add b) := by
  rw [padd_comm c a,padd_comm c b]; exact le_add_right h
theorem le_add {a b c d : Phi} (h1 : Le a b) (h2 : Le c d) : Le (a.add c) (b.add d) :=
  le_trans (le_add_right h1) (le_add_left h2)

theorem le_nonneg {a b : Phi} (ha : NN a) (h : Le a b) : NN b := by
  have h' := nn_add ha h
  have he : a.add (b.sub a)=b := by apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rwa [he] at h'
theorem lt_pos {a b : Phi} (ha : a.positive=true) (h : Le a b) : b.positive=true := by
  have h' := positive_add_weak ha h
  have he : a.add (b.sub a)=b := by apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rwa [he] at h'

theorem le_sq {a b : Phi} (h : Le a b) (ha : NN a) (hb : NN b) : Le (sq a) (sq b) :=
  le_mul h h ha hb

theorem lt_sq {a b : Phi} (h : Lt a b) (ha : a.positive=true) (hb : NN b) : Lt (sq a) (sq b) :=
  lt_mul h (lt_le h) ha hb

theorem le_cancel_right {a b c : Phi} (h : Le (a.mul c) (b.mul c)) (hc : c.positive=true) : Le a b := by
  rcases compare_total b a with hba|hab
  · exact hba
  · -- compare_total alone does not tell equality; use strict trichotomy.
    rcases positive_trichotomy (b.sub a) with hz|hp|hn
    · exact Or.inl hz
    · exact Or.inr hp
    · rw [neg_sub_swap] at hn
      have hh := lt_mul_right (a:=b) (b:=a) (c:=c) hn hc
      have hf := nn_not_negative h
      rw [neg_sub_swap] at hf
      exact False.elim (by unfold Lt at hh; simp_all)
theorem le_cancel_left {a b c : Phi} (h : Le (c.mul a) (c.mul b)) (hc : c.positive=true) : Le a b := by
  rw [pmul_comm c a,pmul_comm c b] at h
  exact le_cancel_right h hc

theorem lt_cancel_right {a b c : Phi} (h : Lt (a.mul c) (b.mul c)) (hc : c.positive=true) : Lt a b := by
  rcases positive_trichotomy (b.sub a) with hz|hp|hn
  · have he : b=a := by apply phi_ext <;> have hh := congrArg Phi.a hz <;> have hh' := congrArg Phi.b hz <;> simp [Phi.sub,Phi.zero] at * <;> omega
    subst b; unfold Lt at h
    have hr := nn_not_negative (compare_refl (a.mul c))
    rw [neg_sub_swap] at hr
    simp_all
  · exact hp
  · rw [neg_sub_swap] at hn
    have hh := lt_mul_right (a:=b) (b:=a) (c:=c) hn hc
    have hf := neg_positive_false h
    rw [neg_sub_swap] at hf
    unfold Lt at hh
    simp_all
theorem lt_cancel_left {a b c : Phi} (h : Lt (c.mul a) (c.mul b)) (hc : c.positive=true) : Lt a b := by
  rw [pmul_comm c a,pmul_comm c b] at h
  exact lt_cancel_right h hc

theorem le_neg {a b : Phi} (h : Le a b) : Le (pneg b) (pneg a) := by
  unfold Le at *
  have he : (pneg a).sub (pneg b)=b.sub a := by apply phi_ext <;> simp [pneg,Phi.zero,Phi.sub] <;> omega
  rwa [he]

end HyperbolicBugma.FermiFieldOrder
