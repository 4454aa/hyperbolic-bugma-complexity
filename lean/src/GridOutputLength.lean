import FermiEncoding
namespace HyperbolicBugma.ReductionEncoding
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.CoefficientBound HyperbolicBugma.InputLength
open HyperbolicBugma.InputResolve HyperbolicBugma.FermiMacroFrames

/-- Each column/row template is bounded locally; the grid placement may be
exponentially far in ordinary Euclidean coordinates but not in bit length. -/
theorem grid_output_length {n : Nat} (I : LevelInput n) (M b : Nat)
    (h : ∀ k : Fin n, ∃ i j : Nat, ∃ v : Vec,
      i+j≤M ∧ vn v<2^b ∧ I.centers[k]=shift (macroFrame i j) v) :
    inputLength I≤n*(30*M+6*b+54) := by
  have H : ∀ k : Fin n, vn I.centers[k]<2^(5*M+b+6) := by
    intro k
    obtain ⟨i,j,v,hij,hv,he⟩:=h k
    rw [he]
    exact Nat.lt_of_lt_of_le (macro_point_norm i j v b hv)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have B:=inputLength_upper I (5*M+b+6) H
  have he : 6*(5*M+b+6+2)+6=30*M+6*b+54 := by omega
  rw [he] at B
  exact B

/-- Linear many cells, linearly many macro columns, and a fixed local template
give a quadratic bound on the output length of the reduction. -/
theorem grid_quadratic {n : Nat} (I : LevelInput n) (N C D b : Nat)
    (hn : n≤C*(N+1))
    (h : ∀ k : Fin n, ∃ i j : Nat, ∃ v : Vec,
      i+j≤D*(N+1) ∧ vn v<2^b ∧ I.centers[k]=shift (macroFrame i j) v) :
    inputLength I≤(C*(30*D+6*b+54))*(N+1)^2 := by
  have H:=grid_output_length I (D*(N+1)) b h
  have A : 30*(D*(N+1))+6*b+54 ≤ (30*D+6*b+54)*(N+1) := by
    simp only [Nat.add_mul,←Nat.mul_assoc,Nat.mul_add]
    omega
  calc
    _ ≤ n*(30*(D*(N+1))+6*b+54) := H
    _ ≤ (C*(N+1))*((30*D+6*b+54)*(N+1)) := Nat.mul_le_mul hn A
    _ = (C*(30*D+6*b+54))*(N+1)^2 := by rw [Nat.pow_succ,Nat.pow_one]; ac_rfl

end HyperbolicBugma.ReductionEncoding
