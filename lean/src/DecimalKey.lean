import CanonicalFrame

/-! The actual comma-separated signed decimal centre address is injective.
This closes the final key-encoding hypothesis of canonical frame recovery. -/
namespace HyperbolicBugma.DecimalKey
open HyperbolicBugma.Physical HyperbolicBugma.CanonicalFrame HyperbolicBugma.Periodic

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

theorem digit_value : ∀ r : Fin 10, digitVal (Nat.digitChar r.val)=r.val := by decide
theorem digit_clean : ∀ r : Fin 10, Nat.digitChar r.val ≠ ',' ∧ Nat.digitChar r.val ≠ '-' := by decide

def digitsValue : List Char→Nat
  | [] => 0
  | c::cs => digitVal c*10^cs.length+digitsValue cs

theorem digitsCore_value (fuel n : Nat) (ds : List Char) (hn : n<fuel) :
    digitsValue (Nat.toDigitsCore 10 fuel n ds)=n*10^ds.length+digitsValue ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    have hmod : n%10<10 := Nat.mod_lt _ (by decide)
    have hv : digitVal (Nat.digitChar (n%10))=n%10 := digit_value ⟨n%10,hmod⟩
    simp only [Nat.toDigitsCore]
    split
    · rename_i he
      have hn10 : n<10 := by omega
      have hv' := digit_value ⟨n,hn10⟩
      simp only [digitsValue,Nat.mod_eq_of_lt hn10,hv']
    · rename_i he
      have hp : 0<n := by omega
      have hq := Nat.div_lt_self hp (show 1<10 by decide)
      have H := ih (n/10) (Nat.digitChar (n%10)::ds) (by omega)
      rw [H]
      simp only [List.length_cons,Nat.pow_succ,digitsValue,hv]
      have heq : (n/10)*10+n%10=n := by omega
      have heq' : n/10*(10^ds.length*10)=(n/10*10)*10^ds.length := by ac_rfl
      rw [heq',←Nat.add_assoc,←Nat.add_mul,heq]

theorem digits_value (n : Nat) : digitsValue (Nat.toDigits 10 n)=n := by
  unfold Nat.toDigits
  rw [digitsCore_value (n+1) n [] (by omega)]
  simp [digitsValue]

def clean (cs : List Char) : Prop := ','∉cs ∧ '-'∉cs

theorem digitsCore_clean (fuel n : Nat) (ds : List Char) (hds : clean ds) :
    clean (Nat.toDigitsCore 10 fuel n ds) := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ f ih =>
    have hd := digit_clean ⟨n%10,Nat.mod_lt _ (by decide)⟩
    have hh : clean (Nat.digitChar (n%10)::ds) := by
      simp only [clean,List.mem_cons,not_or]
      exact ⟨⟨Ne.symm hd.1,hds.1⟩,⟨Ne.symm hd.2,hds.2⟩⟩
    simp only [Nat.toDigitsCore]
    split
    · exact hh
    · exact ih _ _ hh

theorem digits_clean (n : Nat) : clean (Nat.toDigits 10 n) := by
  unfold Nat.toDigits
  exact digitsCore_clean _ _ [] (by simp [clean])

def intChars : Int→List Char
  | .ofNat n => Nat.toDigits 10 n
  | .negSucc n => '-'::Nat.toDigits 10 (n+1)

theorem intChars_string (x : Int) : (toString x).data=intChars x := by
  cases x <;> rfl

theorem intChars_no_comma (x : Int) : ','∉intChars x := by
  cases x with
  | ofNat n => exact (digits_clean n).1
  | negSucc n =>
    simp [intChars]
    exact (digits_clean (n+1)).1

theorem intChars_injective {x y : Int} (h : intChars x=intChars y) : x=y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      have H := congrArg digitsValue h
      change digitsValue (Nat.toDigits 10 a)=digitsValue (Nat.toDigits 10 b) at H
      rw [digits_value,digits_value] at H
      rw [H]
    | negSucc b =>
      have H := (digits_clean a).2
      change Nat.toDigits 10 a='-'::Nat.toDigits 10 (b+1) at h
      rw [h] at H
      simp at H
  | negSucc a =>
    cases y with
    | ofNat b =>
      have H := (digits_clean b).2
      change '-'::Nat.toDigits 10 (a+1)=Nat.toDigits 10 b at h
      rw [←h] at H
      simp at H
    | negSucc b =>
      change '-'::Nat.toDigits 10 (a+1)='-'::Nat.toDigits 10 (b+1) at h
      have H := congrArg digitsValue (List.cons.inj h).2
      rw [digits_value,digits_value] at H
      have he : a=b := by omega
      rw [he]

theorem split_comma {a b c d : List Char} (ha : ','∉a) (hb : ','∉b)
    (h : a++','::c = b++','::d) : a=b ∧ c=d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp at h; exact ⟨rfl,h⟩
    | cons x xs =>
      simp [List.cons_append] at h
      exact False.elim (hb (List.mem_cons.mpr (Or.inl h.1)))
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [List.cons_append] at h
      exact False.elim (ha (List.mem_cons.mpr (Or.inl h.1.symm)))
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨he,hh⟩ := ih (fun hm=>ha (List.mem_cons_of_mem x hm))
        (fun hm=>hb (List.mem_cons_of_mem y hm)) h.2
      exact ⟨by rw [h.1,he],hh⟩

theorem decimalKey_data (v : Vec) : (decimalKey v).data=
    intChars v.k.a ++ (','::(intChars v.k.b ++ (','::(intChars v.x.a ++
     (','::(intChars v.x.b ++ (','::(intChars v.y.a ++ (','::intChars v.y.b))))))))) := by
  unfold decimalKey
  simp [String.intercalate,String.intercalate.go,intChars_string,String.data_append,List.append_assoc]

theorem decimalKey_injective {u v : Vec} (h : decimalKey u=decimalKey v) : u=v := by
  have H := congrArg String.data h
  rw [decimalKey_data,decimalKey_data] at H
  obtain ⟨h1,H⟩ := split_comma (intChars_no_comma u.k.a) (intChars_no_comma v.k.a) H
  obtain ⟨h2,H⟩ := split_comma (intChars_no_comma u.k.b) (intChars_no_comma v.k.b) H
  obtain ⟨h3,H⟩ := split_comma (intChars_no_comma u.x.a) (intChars_no_comma v.x.a) H
  obtain ⟨h4,H⟩ := split_comma (intChars_no_comma u.x.b) (intChars_no_comma v.x.b) H
  obtain ⟨h5,h6⟩ := split_comma (intChars_no_comma u.y.a) (intChars_no_comma v.y.a) H
  exact vec_ext (phi_ext (intChars_injective h1) (intChars_injective h2))
    (phi_ext (intChars_injective h3) (intChars_injective h4))
    (phi_ext (intChars_injective h5) (intChars_injective h6))

theorem actual_canonical_resolve (ds : List (Fin 4)) :
    canonicalResolve decimalKey (CoefficientBound.follow RoomTransport.origin ds).c0=
      some (canonicalNormalize decimalKey (CoefficientBound.follow RoomTransport.origin ds)) :=
  canonical_resolve_correct decimalKey (fun h=>decimalKey_injective h) ds

end HyperbolicBugma.DecimalKey
