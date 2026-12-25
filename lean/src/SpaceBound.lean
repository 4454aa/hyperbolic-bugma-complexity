import StateBound
import Segments

namespace HyperbolicBugma.SpaceBound
open HyperbolicBugma

theorem nat_le_two_pow (n : Nat) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp : 0<2^n := Nat.pow_pos (by decide)
    omega

def bits (n : Nat) := 8*n+6

theorem size_le_binary (n : Nat) : stateBound n ≤ 2^(bits n) := by
  unfold stateBound bits
  have h₁ : 42≤2^6 := by decide
  have h₂ : 97^n≤(2^7)^n := Nat.pow_le_pow_left (by decide) _
  have h := Nat.mul_le_mul (Nat.mul_le_mul h₁ (nat_le_two_pow n)) h₂
  calc
    42*n*97^n ≤ 2^6*2^n*(2^7)^n := h
    _ = 2^(8*n+6) := by
      rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
      congr 1
      omega

def binaryCode {n : Nat} (s : StableState n) : Fin (2^(bits n)) :=
  ⟨(stableCode s).val, Nat.lt_of_lt_of_le (stableCode s).isLt (size_le_binary n)⟩

theorem binaryCode_injective {n : Nat} {s t : StableState n}
    (h : binaryCode s=binaryCode t) : s=t := by
  apply stableCode_injective
  have hh : (binaryCode s).val=(binaryCode t).val := congrArg Fin.val h
  exact Fin.ext hh

/-- Nondeterministic counter space and state coding both use this exact
    linear number of bits. No bound on the cost of computing an action
    is assumed here. -/
theorem encoded_path_bound {n : Nat} {R : StableState n → StableState n → Prop}
    {s t : StableState n} {xs : List (StableState n)} (p : HyperbolicBugma.Path R s t xs) :
    ∃ ys, HyperbolicBugma.Path R s t ys ∧ ys.Nodup ∧ ys.length-1<2^(bits n) := by
  obtain ⟨ys,hp,hn,hb⟩ := finite_run_bound p
  exact ⟨ys,hp,hn,Nat.lt_of_lt_of_le hb (size_le_binary n)⟩

namespace Divide
open HyperbolicBugma.Segments

variable {S : Type}

/-- Recursive length-doubling formulation of bounded reachability. -/
def Reach (R : S → S → Prop) : Nat → S → S → Prop
  | 0,s,t => s=t ∨ R s t
  | k+1,s,t => ∃ u, Reach R k s u ∧ Reach R k u t

theorem path_split {R : S → S → Prop} {s t : S} {n : Nat}
    (p : Segments.Path R s t n) (m : Nat) (hm : m≤n) :
    ∃ u, Segments.Path R s u m ∧ Segments.Path R u t (n-m) := by
  induction p generalizing m with
  | nil s =>
    have he : m=0 := by omega
    subst m
    exact ⟨s,Segments.Path.nil _,Segments.Path.nil _⟩
  | @cons s u t n he p ih =>
    cases m with
    | zero => exact ⟨s,Segments.Path.nil _,Segments.Path.cons he p⟩
    | succ m =>
      obtain ⟨v,ha,hb⟩ := ih m (by omega)
      refine ⟨v,Segments.Path.cons he ha,?_⟩
      simpa using hb

theorem reach_iff_path {R : S → S → Prop} (k : Nat) (s t : S) :
    Reach R k s t ↔ ∃ n, n≤2^k ∧ Segments.Path R s t n := by
  induction k generalizing s t with
  | zero =>
    constructor
    · intro h
      rcases h with he|hr
      · subst t
        exact ⟨0,by decide,Segments.Path.nil _⟩
      · exact ⟨1,by decide,Segments.Path.cons hr (Segments.Path.nil _)⟩
    · rintro ⟨n,hn,hp⟩
      have h : n=0 ∨ n=1 := by simp at hn; omega
      rcases h with he|he <;> subst n
      · cases hp
        exact Or.inl rfl
      · cases hp with
        | cons h p =>
          cases p
          exact Or.inr h
  | succ k ih =>
    constructor
    · rintro ⟨u,ha,hb⟩
      obtain ⟨a,ha',pa⟩ := (ih s u).mp ha
      obtain ⟨b,hb',pb⟩ := (ih u t).mp hb
      exact ⟨a+b,by rw [Nat.pow_succ]; omega,path_append pa pb⟩
    · rintro ⟨n,hn,hp⟩
      let m := min n (2^k)
      have hm : m≤n := Nat.min_le_left _ _
      obtain ⟨u,pa,pb⟩ := path_split hp m hm
      refine ⟨u,(ih s u).mpr ⟨m,Nat.min_le_right _ _,pa⟩,(ih u t).mpr ⟨n-m,?_,pb⟩⟩
      rw [Nat.pow_succ] at hn
      unfold m
      omega



/-- The counter enumerates possible middle vertices without constructing an
    exponentially large list. The recursive call is in tail position. -/
def existsBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => if p n then true else existsBelow p n

theorem existsBelow_spec (p : Nat → Bool) (n : Nat) :
    existsBelow p n=true ↔ ∃ i, i<n ∧ p i=true := by
  induction n with
  | zero => simp [existsBelow]
  | succ n ih =>
    by_cases he : p n=true
    · simp [existsBelow,he]
      exact ⟨n,by omega,he⟩
    · simp [existsBelow,he,ih]
      constructor
      · rintro ⟨i,hi,hp⟩
        exact ⟨i,by omega,hp⟩
      · rintro ⟨i,hi,hp⟩
        have hne : i≠n := by intro h; subst i; contradiction
        exact ⟨i,by omega,hp⟩

def checkReach {M : Nat} (edge : Fin M → Fin M → Bool) :
    Nat → Fin M → Fin M → Bool
  | 0,s,t => s==t || edge s t
  | k+1,s,t => existsBelow (fun i =>
      if hi : i<M then checkReach edge k s ⟨i,hi⟩ && checkReach edge k ⟨i,hi⟩ t
      else false) M

theorem checkReach_correct {M : Nat} (edge : Fin M → Fin M → Bool)
    (k : Nat) (s t : Fin M) :
    checkReach edge k s t=true ↔ Reach (fun u v => edge u v=true) k s t := by
  induction k generalizing s t with
  | zero => simp [checkReach,Reach]
  | succ k ih =>
    unfold checkReach Reach
    rw [existsBelow_spec]
    constructor
    · rintro ⟨i,hi,hh⟩
      simp [hi,ih] at hh
      exact ⟨⟨i,hi⟩,hh⟩
    · rintro ⟨i,ha,hb⟩
      have hi := i.isLt
      exact ⟨i.val,hi,by simpa [hi,ih,ha,hb]⟩

/-- The exact algorithmic search over a finite state code has logarithmic
    recursion depth in its allowable path length. Here it is specialized to
    the exponential linear-bit counter bound. -/
theorem finite_search_correct (B : Nat) (edge : Fin (2^B) → Fin (2^B) → Bool)
    (s t : Fin (2^B)) :
    checkReach edge B s t=true ↔
    ∃ n, n≤2^B ∧ Segments.Path (fun u v => edge u v=true) s t n := by
  rw [checkReach_correct,reach_iff_path]

/-- Explicit frame payload sizes for the deterministic midpoint traversal:
    two endpoints, the candidate midpoint, the two-way branch flag. Depth
    is separately stored in a counter; only one recursive branch is active. -/
structure SearchFrame (B : Nat) where
  left : Fin (2^B)
  right : Fin (2^B)
  middle : Fin (2^B)
  branch : Fin 2
  deriving DecidableEq

def frameCode {B : Nat} (r : SearchFrame B) : Fin ((2^B)*(2^B)*(2^B)*2) :=
  pairCode (pairCode (pairCode r.left r.right) r.middle) r.branch

theorem frameCode_injective {B : Nat} {a b : SearchFrame B} (h : frameCode a=frameCode b) : a=b := by
  obtain ⟨h1,h2⟩ := pairCode_injective h
  obtain ⟨h3,h4⟩ := pairCode_injective h1
  obtain ⟨h5,h6⟩ := pairCode_injective h3
  cases a; cases b; simp_all

theorem frameBits (B : Nat) : (2^B)*(2^B)*(2^B)*2 = 2^(3*B+1) := by
  rw [← Nat.pow_add,← Nat.pow_add,show (2:Nat)=2^1 by decide,← Nat.pow_add]
  congr 1
  omega

theorem stackCapacity (B depth : Nat) (hd : depth≤B+1) :
    ((2^B)*(2^B)*(2^B)*2)^depth≤2^((3*B+1)*(B+1)) := by
  rw [frameBits,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)

end Divide
end HyperbolicBugma.SpaceBound
