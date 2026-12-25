import InputLength
import FermiMacroFrames

namespace HyperbolicBugma.ReductionEncoding
open HyperbolicBugma.Physical HyperbolicBugma.Periodic
open HyperbolicBugma.CoefficientBound HyperbolicBugma.InputLength
open HyperbolicBugma.DecimalKey HyperbolicBugma.InputResolve
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiLocalCoordinates
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- An integer of at most b binary digits needs at most b+1 decimal digits,
irrespective of the fuel used by the decimal conversion. -/
theorem decimal_core_length (b fuel n : Nat) (ds : List Char)
    (h : n < 2^b) :
    (Nat.toDigitsCore 10 fuel n ds).length ≤ b+1+ds.length := by
  induction b generalizing fuel n ds with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    cases fuel <;> simp [Nat.toDigitsCore] <;> omega
  | succ b ih =>
    cases fuel with
    | zero => simp [Nat.toDigitsCore]
    | succ f =>
      simp only [Nat.toDigitsCore]
      split
      · simp; omega
      · have h' : n/10 < 2^b := by
          rw [Nat.pow_succ] at h
          omega
        have H := ih f (n/10) (Nat.digitChar (n%10)::ds) h'
        simp only [List.length_cons] at H
        omega

theorem int_length_upper (x : Int) (b : Nat) (h : x.natAbs<2^b) :
    (intChars x).length≤b+2 := by
  cases x with
  | ofNat n =>
    have H := decimal_core_length b (n+1) n [] h
    change (Nat.toDigits 10 n).length≤b+2
    unfold Nat.toDigits
    simp at H
    omega
  | negSucc n =>
    have H := decimal_core_length b (n+2) (n+1) [] h
    change (('-'::Nat.toDigits 10 (n+1))).length≤b+2
    unfold Nat.toDigits
    rw [show n+1+1=n+2 by omega]
    simp at H ⊢
    omega

theorem keyLength_upper (v : Vec) (b : Nat) (h : vn v<2^b) :
    keyLength v ≤ 6*(b+2)+5 := by
  unfold vn pn at h
  rw [keyLength_eq]
  have a := int_length_upper v.k.a b (by omega)
  have b' := int_length_upper v.k.b b (by omega)
  have c := int_length_upper v.x.a b (by omega)
  have d := int_length_upper v.x.b b (by omega)
  have e := int_length_upper v.y.a b (by omega)
  have f := int_length_upper v.y.b b (by omega)
  omega

theorem sum_bounded {xs : List Nat} (B : Nat) (h : ∀ x ∈ xs, x≤B) :
    xs.sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    have H := h x (by simp)
    have H' := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Encoding length is polynomial in the cell count and coordinate bit width. -/
theorem inputLength_upper {n : Nat} (I : LevelInput n) (b : Nat)
    (h : ∀ i : Fin n, vn I.centers[i]<2^b) :
    inputLength I≤n*(6*(b+2)+6) := by
  have H := sum_bounded (6*(b+2)+5)
    (xs:=(List.finRange n).map (fun i=>keyLength I.centers[i]))
    (by intro x hx; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
        exact keyLength_upper _ b (h i))
  simp only [List.length_map,List.length_finRange] at H
  unfold inputLength
  calc
    _ ≤ n + n*(6*(b+2)+5) := Nat.add_le_add_left H n
    _ = n*(6*(b+2)+6) := by simp only [Nat.mul_add]; omega

theorem compose_bound (F G : Frame) : fn (compose F G)≤2*fn F*fn G := by
  have h0:=shift_bound F G.c0
  have h1:=shift_bound F G.c1
  have h2:=shift_bound F G.c2
  change vn (shift F G.c0)+vn (shift F G.c1)+vn (shift F G.c2)≤2*fn F*(vn G.c0+vn G.c1+vn G.c2)
  simp only [Nat.mul_add]
  omega
end HyperbolicBugma.ReductionEncoding
