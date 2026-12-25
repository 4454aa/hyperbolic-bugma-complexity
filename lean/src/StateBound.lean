import Std

namespace HyperbolicBugma

/-- Mixed-radix encoding: no extensional assumption about the game rules. -/
def pairCode {m n : Nat} (x : Fin m) (y : Fin n) : Fin (m*n) :=
  ⟨x.val + m*y.val, by
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt y.isLt)
    rw [Nat.mul_succ] at h
    have hx := x.isLt
    omega⟩

theorem pairCode_injective {m n : Nat} {x x' : Fin m} {y y' : Fin n}
    (h : pairCode x y = pairCode x' y') : x = x' ∧ y = y' := by
  have he := congrArg Fin.val h
  change x.val+m*y.val = x'.val+m*y'.val at he
  have hm : 0 < m := Nat.zero_lt_of_lt x.isLt
  have a := congrArg (fun k : Nat => k % m) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at a
  have b := congrArg (fun k : Nat => k / m) he
  simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt x'.isLt, Nat.zero_add] at b
  exact ⟨Fin.ext a, Fin.ext b⟩

/-- One empty state, 24 entity types each in four orientations. -/
inductive Board : Nat → Type where
  | nil : Board 0
  | cons {n : Nat} (cell : Fin 97) (tail : Board n) : Board (n+1)
  deriving DecidableEq

def boardCode : {n : Nat} → Board n → Fin (97^n)
  | _, .nil => ⟨0, by decide⟩
  | _, .cons x xs => Fin.cast (Nat.pow_succ 97 _).symm (pairCode (boardCode xs) x)

theorem boardCode_injective {n : Nat} {a b : Board n} (eq : boardCode a = boardCode b) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      have hh := congrArg Fin.val eq
      change (pairCode (boardCode xs) x).val = (pairCode (boardCode ys) y).val at hh
      obtain ⟨ht,hc⟩ := pairCode_injective (Fin.ext hh)
      have h := ih ht
      subst y; subst ys; rfl

/-- The state bound deliberately permits all bit patterns, including ones
which are illegal or unreachable in the actual game. -/
structure StableState (n : Nat) where
  board : Board n
  player : Fin n
  theme : Fin 7
  invincible : Fin 2
  terminal : Fin 3
  deriving DecidableEq

def stateBound (n : Nat) : Nat := 42*n*97^n

def stableCode {n : Nat} (s : StableState n) : Fin (stateBound n) :=
  pairCode (pairCode (pairCode (pairCode s.theme s.invincible) s.terminal) s.player) (boardCode s.board)

theorem stableCode_injective {n : Nat} {a b : StableState n} (h : stableCode a = stableCode b) : a = b := by
  obtain ⟨h₁,hb⟩ := pairCode_injective h
  obtain ⟨h₂,hp⟩ := pairCode_injective h₁
  obtain ⟨h₃,ht⟩ := pairCode_injective h₂
  obtain ⟨hth,hi⟩ := pairCode_injective h₃
  have hboard := boardCode_injective hb
  cases a; cases b; simp_all

private theorem nodup_bounded (n : Nat) (xs : List Nat) (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have h := hb x (by simp); omega
  | succ n ih =>
    by_cases h : n ∈ xs
    · have hsmall : ∀ x ∈ xs.erase n, x < n := by
        intro x hx
        obtain ⟨hne,hm⟩ := (hn.mem_erase_iff.mp hx)
        have := hb x hm
        omega
      have hl := ih (xs.erase n) (hn.erase n) hsmall
      rw [List.length_erase_of_mem h] at hl
      omega
    · apply Nat.le_trans (ih xs hn ?_) (Nat.le_succ n)
      intro x hx
      have hb' := hb x hx
      have hne : x ≠ n := fun he => h (he ▸ hx)
      omega

private theorem encoded_nodup {α : Type} (f : α → Nat) (hf : ∀ {a b}, f a = f b → a = b)
    (xs : List α) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih h₂⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    have hab := hf he
    exact h₁ (hab ▸ hb)

theorem stable_list_bound {n : Nat} (xs : List (StableState n)) (h : xs.Nodup) :
    xs.length ≤ stateBound n := by
  let f := fun (s : StableState n) => (stableCode s).val
  have hf : ∀ {a b}, f a = f b → a = b := fun he => stableCode_injective (Fin.ext he)
  have hn := encoded_nodup f hf xs h
  have hb : ∀ x ∈ xs.map f, x < stateBound n := by
    intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    exact (stableCode s).isLt
  simpa using nodup_bounded (stateBound n) (xs.map f) hn hb

/-- A list of states along an arbitrary finite directed graph walk. -/
inductive Path {α : Type} (R : α → α → Prop) : α → α → List α → Prop where
  | nil (s : α) : Path R s s [s]
  | cons {s t u xs} : R s t → Path R t u xs → Path R s u (s :: xs)

theorem Path.nonempty {α : Type} {R : α → α → Prop} {s t : α} {xs : List α}
    (p : Path R s t xs) : xs ≠ [] := by cases p <;> simp

theorem Path.suffix {α : Type} {R : α → α → Prop} {s t a : α} {xs : List α}
    (p : Path R s t xs) (ha : a ∈ xs) : ∃ ys, Path R a t ys ∧ ys.Sublist xs := by
  induction p with
  | nil s => simp at ha; subst a; exact ⟨[s],Path.nil s,List.Sublist.refl _⟩
  | cons h p ih =>
    rcases List.mem_cons.mp ha with he | hm
    · subst a; exact ⟨_,Path.cons h p,List.Sublist.refl _⟩
    · obtain ⟨ys,hy,hy'⟩ := ih hm
      exact ⟨ys,hy,hy'.trans (List.sublist_cons_self _ _)⟩

theorem Path.simple {α : Type} [DecidableEq α] {R : α → α → Prop} {s t : α} {xs : List α}
    (p : Path R s t xs) : ∃ ys, Path R s t ys ∧ ys.Nodup := by
  induction p with
  | nil s => exact ⟨[s],Path.nil s,by simp⟩
  | @cons s t u xs h p ih =>
    obtain ⟨ys,hy,hy'⟩ := ih
    by_cases hm : s ∈ ys
    · obtain ⟨zs,hz,hsub⟩ := hy.suffix hm
      exact ⟨zs,hz,hy'.sublist hsub⟩
    · exact ⟨s::ys,Path.cons h hy,List.nodup_cons.mpr ⟨hm,hy'⟩⟩

/-- Any successful finite-state run can be shortened below the state count.
The number of moves is one less than the number of visited states. -/
theorem finite_run_bound {n : Nat} {R : StableState n → StableState n → Prop}
    {s t : StableState n} {xs : List (StableState n)} (p : Path R s t xs) :
    ∃ ys, Path R s t ys ∧ ys.Nodup ∧ ys.length - 1 < 42*n*97^n := by
  obtain ⟨ys,hy,hn⟩ := p.simple
  have hb := stable_list_bound ys hn
  have hpos : 0 < ys.length := by
    cases ys with
    | nil => exact False.elim (hy.nonempty rfl)
    | cons => simp
  exact ⟨ys,hy,hn,by unfold stateBound at hb; omega⟩

end HyperbolicBugma
