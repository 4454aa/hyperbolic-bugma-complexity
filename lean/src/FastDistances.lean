import Std
namespace HyperbolicBugma.FastDistances

/-- A dense, independently verifiable distance certificate. Each slot is
unvisited or contains a distance and a parent. -/
structure Label where
  cost : Nat
  parent : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Table := Array (Option Label)
def lookup (T : Table) (p : Nat) : Option Label := T[p]?.getD none

def present (T : Table) (p : Nat) : Bool := (lookup T p).isSome

def generate (N root : Nat) (next : Nat→List Nat) : Table := Id.run do
  let mut T : Table := Array.replicate N none
  if root≥N then return T
  T := T.set! root (some ⟨0,root⟩)
  let mut queue := #[root]
  for i in [:N] do
    if i≥queue.size then break
    let p := queue[i]!
    let some a := lookup T p | return T
    for q in next p do
      if q<N && !(present T q) then
        T := T.set! q (some ⟨a.cost+1,p⟩)
        queue := queue.push q
  return T

def checkEdge (T : Table) (a : Label) (v : Nat) : Bool :=
  match lookup T v with
  | none=>false
  | some b=>decide (b.cost≤a.cost+1)

def checkAt (T : Table) (root : Nat) (next : Nat→List Nat) (u : Nat) : Bool :=
  match lookup T u with
  | none=>true
  | some a =>
    (next u).all (checkEdge T a) &&
      if u==root then a.cost==0
      else match lookup T a.parent with
        | none=>false
        | some b=> b.cost+1==a.cost && (next a.parent).contains u

def check (T : Table) (root : Nat) (next : Nat→List Nat) : Bool :=
  decide (lookup T root=some ⟨0,root⟩) && (List.range T.size).all (checkAt T root next)

theorem lookup_bound {T : Table} {u : Nat} {a : Label} (h : lookup T u=some a) : u<T.size := by
  by_cases hn : u<T.size
  · exact hn
  · have hu : T[u]?=none := Array.getElem?_eq_none (by omega)
    simp [lookup,hu] at h

theorem slot_checked {T : Table} {root : Nat} {next : Nat→List Nat}
    (h : check T root next=true) {u : Nat} {a : Label} (hu : lookup T u=some a) :
    checkAt T root next u=true := by
  simp only [check,Bool.and_eq_true] at h
  have h' := h.2
  exact List.all_eq_true.mp h' u (List.mem_range.mpr (lookup_bound hu))

inductive Walk (next : Nat→List Nat) : Nat→Nat→Nat→Prop where
  | nil (u) : Walk next u u 0
  | cons {u v w n} : v∈next u → Walk next v w n → Walk next u w (n+1)

theorem walk_append {next : Nat→List Nat} {u v w k l}
    (a : Walk next u v k) (b : Walk next v w l) : Walk next u w (k+l) := by
  induction a with
  | nil => simpa using b
  | cons he _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Walk.cons he (ih b)

theorem walk_bound {T : Table} {root : Nat} {next : Nat→List Nat}
    (h : check T root next=true) {u v n} (w : Walk next u v n)
    {a : Label} (ha : lookup T u=some a) :
    ∃ b, lookup T v=some b ∧ b.cost≤a.cost+n := by
  induction w generalizing a with
  | nil => exact ⟨a,ha,by omega⟩
  | cons he _ ih =>
    have hs := slot_checked h ha
    simp only [checkAt,ha,Bool.and_eq_true] at hs
    have hEdge := List.all_eq_true.mp hs.1 _ he
    simp only [checkEdge] at hEdge
    split at hEdge
    · contradiction
    · next b hb =>
      have hbc : b.cost≤a.cost+1 := of_decide_eq_true hEdge
      obtain ⟨c,hc,hc'⟩ := ih hb
      exact ⟨c,hc,by omega⟩

theorem parent_witness {T : Table} {root : Nat} {next : Nat→List Nat}
    (hc : check T root next=true) {u : Nat} {a : Label} (ha : lookup T u=some a) :
    Walk next root u a.cost := by
  have H (n : Nat) : ∀ u a, lookup T u=some a → a.cost=n → Walk next root u n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u a ha hn
      have hs := slot_checked hc ha
      simp only [checkAt,ha,Bool.and_eq_true] at hs
      have hp := hs.2
      by_cases hu : u=root
      · subst u
        have hzero : a.cost=0 := by simpa using hp
        rw [← hn,hzero]
        exact Walk.nil _
      · simp only [beq_iff_eq,hu,if_false] at hp
        cases hb : lookup T a.parent with
        | none => simp [hb] at hp
        | some b =>
          have ht : b.cost+1=a.cost ∧ u∈next a.parent := by simpa [hb] using hp
          have w := ih b.cost (by omega) a.parent b hb rfl
          have tail : Walk next a.parent u 1 := Walk.cons ht.2 (Walk.nil _)
          simpa [ht.1,hn] using walk_append w tail
  exact H a.cost u a ha rfl

theorem exact_distance {T : Table} {root : Nat} {next : Nat→List Nat}
    (hc : check T root next=true) {u : Nat} {a : Label} (ha : lookup T u=some a) :
    Walk next root u a.cost ∧ ∀ n, Walk next root u n → a.cost≤n := by
  refine ⟨parent_witness hc ha,?_⟩
  intro n w
  have hr : lookup T root=some ⟨0,root⟩ := by
    have hroot := hc
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hroot
    exact hroot.1
  obtain ⟨b,hb,hb'⟩ := walk_bound hc w hr
  rw [ha] at hb
  cases hb
  simpa using hb'

theorem unreachable {T : Table} {root : Nat} {next : Nat→List Nat}
    (hc : check T root next=true) {u : Nat} (hu : lookup T u=none) :
    ∀ n, ¬Walk next root u n := by
  intro n h
  have hr : lookup T root=some ⟨0,root⟩ := by
    have hroot := hc
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hroot
    exact hroot.1
  obtain ⟨a,ha,_⟩ := walk_bound hc h hr
  rw [hu] at ha
  contradiction

end HyperbolicBugma.FastDistances
