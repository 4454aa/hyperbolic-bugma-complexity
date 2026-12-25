import AddressEnumerate

namespace HyperbolicBugma.AddressBitBound
open HyperbolicBugma.AddressCoefficients

theorem K_exp {p B : Nat} (hp : p≤2^B) : K p≤2^(2*B+4) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hp
  have he : 2*2^B*2^B=2*2^(2*B) := by
    rw [Nat.mul_assoc,←Nat.pow_add]
    congr 2
    omega
  rw [he] at h
  have ppos : 0<2^(2*B) := Nat.pow_pos (by decide)
  unfold K
  rw [Nat.pow_add]
  simp only [show (2:Nat)^4=16 by decide]
  omega

theorem T_exp {p B : Nat} (hp : p≤2^B) : T p≤2^(2*B+4) :=
  K_exp hp

theorem T_ge (p : Nat) : p≤T p := by
  by_cases hp : p=0
  · simp [hp,T]
  · have H := Nat.mul_le_mul_right p (show 1≤2*p by omega)
    simp only [Nat.one_mul] at H
    unfold T
    omega

/-- If the magnitude of the centre's first coordinate fits B+1 bits,
all twelve signed tangent coefficients fit a fixed affine function of B. -/
theorem tangentBudget_exp {p B : Nat} (hp : p≤2^B) :
    tangentBudget p≤2^(4*B+15) := by
  have hK := K_exp hp
  have hT := T_exp hK
  have hEq : 2*(2*B+4)+4=4*B+12 := by omega
  rw [hEq] at hT
  have hL := T_ge (K p)
  unfold tangentBudget
  have H : K p+4*T (K p)≤5*2^(4*B+12) := by omega
  have He : 2^(4*B+15)=8*2^(4*B+12) := by
    rw [show 4*B+15=(4*B+12)+3 by omega,Nat.pow_add]
    simp [Nat.mul_comm]
  rw [He]
  omega

theorem enumeration_counter_exp {p B : Nat} (hp : p≤2^B) :
    2*tangentBudget p+1≤2^(4*B+17) := by
  have h := tangentBudget_exp hp
  have ppos : 0<2^(4*B+15) := Nat.pow_pos (by decide)
  rw [show 4*B+17=(4*B+15)+2 by omega,Nat.pow_add]
  simp
  rw [Nat.mul_comm]
  omega

end HyperbolicBugma.AddressBitBound
