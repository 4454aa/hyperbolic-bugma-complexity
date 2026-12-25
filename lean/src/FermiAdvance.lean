import FermiStrip

namespace HyperbolicBugma.FermiAdvance
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.RoomTransport HyperbolicBugma.CenterLattice

theorem line_c_s_gap (a : LinePoint) :
    ((sq a.c).sub (sq a.s)).positive=true := by
  have h : (sq a.c).sub (sq a.s)=(sq a.d).add ((⟨-1,1⟩:Phi).mul (sq a.s)) := by
    rw [←a.norm]
    unfold sq
    apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
  rw [h]
  exact positive_add_weak (positive_mul a.dpos a.dpos)
    (nn_mul (Or.inr (by decide)) (nn_square _))

def advance (a : LinePoint) : LinePoint :=
  ⟨phi.mul (a.c.add a.s),a.c.add (phi.mul a.s),a.d,a.dpos,
  positive_mul (by decide) (positive_sum_of_sq a.cpos (line_c_s_gap a)),
  by
    have h : (sq (phi.mul (a.c.add a.s))).sub (phi.mul (sq (a.c.add (phi.mul a.s))))=
      (sq a.c).sub (phi.mul (sq a.s)) := by
      unfold sq
      apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi,
        Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
    rw [h,a.norm]⟩

def retreat (a : LinePoint) : LinePoint :=
  ⟨phi.mul (a.c.sub a.s),(phi.mul a.s).sub a.c,a.d,a.dpos,
  positive_mul (by decide) (positive_diff_of_sq a.cpos (line_c_s_gap a)),
  by
    have h : (sq (phi.mul (a.c.sub a.s))).sub (phi.mul (sq ((phi.mul a.s).sub a.c)))=
      (sq a.c).sub (phi.mul (sq a.s)) := by
      unfold sq
      apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi,
        Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
    rw [h,a.norm]⟩

theorem line_ext {a b : LinePoint} (h1 : a.c=b.c) (h2 : a.s=b.s) (h3 : a.d=b.d) : a=b := by
  cases a
  cases b
  simp_all

theorem retreat_advance (a : LinePoint) : retreat (advance a)=a := by
  apply line_ext
  · unfold retreat advance
    dsimp only
    apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
  · unfold retreat advance
    dsimp only
    apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
  · rfl

theorem advance_retreat (a : LinePoint) : advance (retreat a)=a := by
  apply line_ext
  · unfold retreat advance
    dsimp only
    apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
  · unfold retreat advance
    dsimp only
    apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi] <;> omega
  · rfl

theorem dot_advance (a b : LinePoint) : lineDot (advance a) (advance b)=lineDot a b := by
  unfold lineDot advance
  dsimp only
  apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

def advanceN : Nat→LinePoint→LinePoint
  | 0,a=>a
  | n+1,a=>advance (advanceN n a)

theorem advanceN_add (i j : Nat) (a : LinePoint) :
    advanceN (i+j) a=advanceN i (advanceN j a) := by
  induction i with
  | zero=>simp [advanceN]
  | succ i ih=>rw [show i+1+j=i+j+1 by omega,advanceN,ih,advanceN]

theorem advanceN_d (i : Nat) (a : LinePoint) : (advanceN i a).d=a.d := by
  induction i with
  | zero=>rfl
  | succ i ih=>exact ih

theorem dot_advanceN (i : Nat) (a b : LinePoint) : lineDot (advanceN i a) (advanceN i b)=lineDot a b := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [advanceN,advanceN,dot_advance,ih]

theorem advance_s_nonneg (a : LinePoint) (ha : NN a.s) : NN (advance a).s :=
  nn_add (Or.inr a.cpos) (nn_mul (Or.inr (by decide)) ha)

theorem advanceN_s_nonneg (i : Nat) (a : LinePoint) (ha : NN a.s) : NN (advanceN i a).s := by
  induction i with
  | zero=>exact ha
  | succ i ih=>exact advance_s_nonneg _ ih

theorem advance_c_lower (a : LinePoint) (ha : NN a.s) :
    Le (phi.mul a.c) (advance a).c := by
  change Le (phi.mul a.c) (phi.mul (a.c.add a.s))
  rw [pmul_add]
  unfold Le
  rw [normSum_sub]
  exact nn_mul (Or.inr (by decide)) ha

theorem advance2_c_lower (a : LinePoint) (ha : NN a.s) :
    Le ((Z 2).mul a.c) (advance (advance a)).c := by
  have h1:=le_mul_left (advance_c_lower a ha) (Or.inr (by decide : phi.positive=true))
  have h2:=le_trans h1 (advance_c_lower _ (advance_s_nonneg a ha))
  rw [←pmul_assoc] at h2
  have h0:=le_mul_right (Or.inr (by decide) : Le (Z 2) (phi.mul phi)) (Or.inr a.cpos)
  exact le_trans h0 h2

theorem advance_even_lower (k : Nat) (a : LinePoint) (ha : NN a.s) :
    Le ((Z ((2:Int)^k)).mul a.c) (advanceN (2*k) a).c := by
  induction k with
  | zero=>
    change Le (Phi.one.mul a.c) a.c
    rw [pone_mul]
    exact le_refl _
  | succ k ih=>
    have he : 2*(k+1)=2*k+2 := by omega
    rw [he,advanceN,advanceN]
    have h1:=le_mul_left ih (integer_nn 2 (by decide))
    have h2:=advance2_c_lower (advanceN (2*k) a) (advanceN_s_nonneg _ _ ha)
    have h3:=le_trans h1 h2
    rw [←pmul_assoc,z_mul,Int.mul_comm (2:Int),←Int.pow_succ] at h3
    exact h3

/-- A pair of samples in two unit intervals whose intervening lattice
    boost count is even, and whose parameters face away from one
    another after removing one common boost, are uniformly far. -/
theorem line_interval_far (k : Nat) (a b : LinePoint)
    (ha : NN (pneg (retreat a).s)) (hb : NN b.s) {K : Int}
    (hK : K<(2:Int)^k) :
    Lt ((Z K).mul (a.d.mul b.d))
      (lineDot a (advanceN (2*k+1) b)) := by
  have he : lineDot a (advanceN (2*k+1) b)=
      lineDot (retreat a) (advanceN (2*k) b) := by
    rw [advanceN]
    have hh := dot_advance (retreat a) (advanceN (2*k) b)
    rwa [advance_retreat] at hh
  rw [he]
  let y:=advanceN (2*k) b
  have h1:=advance_even_lower k b hb
  have hpow : ∀ m : Nat,0≤(2:Int)^m := by
    intro m
    induction m with
    | zero=>decide
    | succ m ih=>rw [Int.pow_succ]; exact Int.mul_nonneg ih (by decide)
  have h2:=le_mul_left (line_c_ge_d b) (integer_nn ((2:Int)^k) (hpow k))
  have hC:=le_trans h2 h1
  have h3:=le_mul (line_c_ge_d (retreat a)) hC (by
    apply nn_mul
    · exact integer_nn _ (hpow k)
    · exact Or.inr b.dpos) (Or.inr (retreat a).cpos)
  have hS:=nn_mul (Or.inr (by decide : phi.positive=true))
    (nn_mul ha (advanceN_s_nonneg (2*k) b hb))
  have hS' : NN (pneg (phi.mul ((retreat a).s.mul y.s))) := by
    unfold y
    have hh : phi.mul ((pneg (retreat a).s).mul (advanceN (2*k) b).s)=
      pneg (phi.mul ((retreat a).s.mul (advanceN (2*k) b).s)) := by
      unfold pneg
      rw [psub_mul,pmul_sub]
      simp only [pmul_comm Phi.zero,pmul_zero]
    rwa [hh] at hS
  have h4 : Le ((retreat a).c.mul y.c) (lineDot (retreat a) y) := by
    unfold Le lineDot pneg at *
    have hh : (((retreat a).c.mul y.c).sub (phi.mul ((retreat a).s.mul y.s))).sub ((retreat a).c.mul y.c)=
      Phi.zero.sub (phi.mul ((retreat a).s.mul y.s)) := by
      apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rwa [hh]
  have h5:=le_trans h3 h4
  change Le (a.d.mul ((Z ((2:Int)^k)).mul b.d)) _ at h5
  rw [show a.d.mul ((Z ((2:Int)^k)).mul b.d)=(Z ((2:Int)^k)).mul (a.d.mul b.d) by simp only [pmul_assoc,pmul_comm,pmul_left_comm]] at h5
  exact lt_trans_le (lt_mul_right (lt_z hK) (positive_mul a.dpos b.dpos)) h5

end HyperbolicBugma.FermiAdvance
