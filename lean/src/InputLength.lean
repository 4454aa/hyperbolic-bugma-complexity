import UpperProfile

namespace HyperbolicBugma.InputLength
open HyperbolicBugma.Physical HyperbolicBugma.CoefficientBound
open HyperbolicBugma.DecimalKey HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.InputResolve HyperbolicBugma.UpperProfile HyperbolicBugma.WorkspaceCount

theorem digitsCore_valid (fuel n : Nat) (ds : List Char)
    (hds : ∀ c ∈ ds, digitVal c < 10) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, digitVal c < 10 := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ f ih =>
    have hm : n%10<10 := Nat.mod_lt _ (by decide)
    have hh : ∀ c ∈ Nat.digitChar (n%10)::ds, digitVal c<10 := by
      intro c hc
      rcases List.mem_cons.mp hc with h | h
      · rw [h, digit_value ⟨n%10,hm⟩]; exact hm
      · exact hds c h
    simp only [Nat.toDigitsCore]
    split
    · exact hh
    · exact ih _ _ hh

theorem digits_valid (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, digitVal c<10 :=
  digitsCore_valid _ _ [] (by simp)

theorem digitsValue_bound (cs : List Char) (h : ∀ c ∈ cs, digitVal c<10) :
    digitsValue cs < 10^cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have hd : digitVal c≤9 := by have := h c (by simp); omega
    have ht := ih (fun c hc => h c (by simp [hc]))
    have hm := Nat.mul_le_mul_right (10^cs.length) hd
    simp only [digitsValue,List.length_cons,Nat.pow_succ]
    omega

theorem natChars_bound (n : Nat) : n≤2^(4*(Nat.toDigits 10 n).length) := by
  have H := digitsValue_bound _ (digits_valid n)
  rw [digits_value] at H
  have H' := Nat.pow_le_pow_left (show 10≤2^4 by decide) (Nat.toDigits 10 n).length
  rw [←Nat.pow_mul] at H'
  omega

theorem intChars_absBound (x : Int) : x.natAbs≤2^(4*(intChars x).length) := by
  cases x with
  | ofNat n => exact natChars_bound n
  | negSucc n =>
    have H := natChars_bound (n+1)
    have M : 2^(4*(Nat.toDigits 10 (n+1)).length)≤2^(4*(intChars (.negSucc n)).length) :=
      Nat.pow_le_pow_right (by decide) (by simp [intChars]; omega)
    exact Nat.le_trans H M

def keyLength (v : Vec) : Nat := (decimalKey v).data.length

theorem keyLength_eq (v : Vec) :
    keyLength v = (intChars v.k.a).length+(intChars v.k.b).length+
      (intChars v.x.a).length+(intChars v.x.b).length+
      (intChars v.y.a).length+(intChars v.y.b).length+5 := by
  unfold keyLength
  rw [decimalKey_data]
  simp only [List.length_append,List.length_cons]
  omega

theorem centerBits (v : Vec) : vn v≤2^(4*keyLength v+3) := by
  have hh := keyLength_eq v
  have hb (x : Int) (h : (intChars x).length≤keyLength v) :
      x.natAbs≤2^(4*keyLength v) :=
    Nat.le_trans (intChars_absBound x)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 := hb v.k.a (by omega)
  have h2 := hb v.k.b (by omega)
  have h3 := hb v.x.a (by omega)
  have h4 := hb v.x.b (by omega)
  have h5 := hb v.y.a (by omega)
  have h6 := hb v.y.b (by omega)
  unfold vn pn
  rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
  omega

/-- Lower bound on all ordinary explicit ASCII/JSON encodings: every
centre key occurs in full and each cell occupies at least one additional
symbol. Additional floor/heading/object fields only enlarge the input. -/
def inputLength {n : Nat} (I : LevelInput n) : Nat :=
  n+((List.finRange n).map (fun i => keyLength I.centers[i])).sum

theorem mem_sum_bound {xs : List Nat} {x : Nat} (h : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst y; simp
    · have H := ih hm
      simp only [List.sum_cons]
      omega

theorem n_le_inputLength {n : Nat} (I : LevelInput n) : n≤inputLength I := by
  unfold inputLength; omega

theorem key_le_inputLength {n : Nat} (I : LevelInput n) (i : Fin n) :
    keyLength I.centers[i]≤inputLength I := by
  have h : keyLength I.centers[i]∈(List.finRange n).map
      (fun i => keyLength I.centers[i]) := List.mem_map.mpr ⟨i,by
        have H : i.val < (List.finRange n).length := by simpa using i.isLt
        have H' : (List.finRange n)[i.val]=i := by
          rw [List.getElem_finRange H]
          apply Fin.ext
          rfl
        rw [←H']
        exact List.getElem_mem H,rfl⟩
  have H := mem_sum_bound h
  unfold inputLength
  omega

theorem bits_by_length {n : Nat} (I : LevelInput n) :
    inputBits I (4*inputLength I+3) := by
  intro i
  exact Nat.le_trans (centerBits I.centers[i])
    (Nat.pow_le_pow_right (by decide) (by have := key_le_inputLength I i; omega))

theorem actual_pspace_by_input_length {n : Nat} (I : LevelInput n)
    (hv : legalCenters I.centers) :
    UpperCertificate I (4*inputLength I+3) ∧
    workspace n (4*inputLength I+3)≤1000000000000000000000000000*(inputLength I+1)^5 := by
  refine ⟨actual_pspace_upper_certificate I _ hv (bits_by_length I),?_⟩
  have H := workspace_polynomial n (4*inputLength I+3)
  have hn := n_le_inputLength I
  have H' : (n+(4*inputLength I+3)+1)^5 ≤ (5*(inputLength I+1))^5 :=
    Nat.pow_le_pow_left (by omega) _
  rw [Nat.mul_pow] at H'
  have hm := Nat.mul_le_mul_left 100000000000000000000000 H'
  simp only [show (5:Nat)^5=3125 by decide] at hm
  omega

end HyperbolicBugma.InputLength
