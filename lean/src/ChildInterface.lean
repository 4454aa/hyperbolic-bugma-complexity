import RecursivePhysical
namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

def endpointStock (n : Nat) (r : Bool) : Stock n :=
  if r then endStock n else startStock n

def Endpoint {n : Nat} (s : State n) : Prop := s.port=1 ∨ s.port=5

structure Exact (n cost : Nat) : Prop where
  forward : WPath (@Edge n) (left n) (right n) cost
  backward : WPath (@Edge n) (right n) (left n) cost
  lowerForward : ∀ k, WPath (@Edge n) (left n) (right n) k → cost≤k
  lowerBackward : ∀ k, WPath (@Edge n) (right n) (left n) k → cost≤k
  uniqueEndpoint : ∀ s t k, (s=left n ∨ s=right n) → WPath (@Edge n) s t k →
    (t.port=1→t=left n) ∧ (t.port=5→t=right n)

def ChildInterface (n cost : Nat) : Prop :=
  ∀ x y k r, Endpoint x → Endpoint y → x.stock=endpointStock n r →
    WPath (@Edge n) x y k →
    ∃ r', y.stock=endpointStock n r' ∧
      ((x.port=y.port ∧ r'=r) ∨
       (x.port=1 ∧ y.port=5 ∧ r=false ∧ r'=true ∧ cost≤k) ∨
       (x.port=5 ∧ y.port=1 ∧ r=true ∧ r'=false ∧ cost≤k))

theorem wrong_left_path {n : Nat} {x y : State (n+1)} {k : Nat}
    (hp : x.port=1) (hs : x.stock=endStock (n+1)) (w : WPath (@Edge (n+1)) x y k) : x=y := by
  cases w with
  | nil => rfl
  | cons h _ => exact False.elim (no_wrong_left hp hs h)

theorem wrong_right_path {n : Nat} {x y : State (n+1)} {k : Nat}
    (hp : x.port=5) (hs : x.stock=startStock (n+1)) (w : WPath (@Edge (n+1)) x y k) : x=y := by
  cases w with
  | nil => rfl
  | cons h _ => exact False.elim (no_wrong_right hp hs h)

theorem interface_zero (c : Nat) : ChildInterface 0 c := by
  intro x y k r hx hy hstock w
  cases w with
  | nil => exact ⟨r,hstock,Or.inl ⟨rfl,rfl⟩⟩
  | cons h _ => exact False.elim (no_edge_zero h)

theorem interface_of_exact {n c : Nat} (ex : Exact (n+1) c) : ChildInterface (n+1) c := by
  intro x y k r hx hy hstock w
  rcases hx with hx|hx
  · cases r with
    | false =>
      have hstart : x=left (n+1) := by cases x; simp_all [left,endpointStock]
      rw [hstart] at w
      have hu := ex.uniqueEndpoint _ _ _ (Or.inl rfl) w
      rcases hy with hy|hy
      · have ht := hu.1 hy
        refine ⟨false,?_,Or.inl ⟨by omega,rfl⟩⟩
        rw [ht]; rfl
      · have ht := hu.2 hy
        refine ⟨true,?_,Or.inr (Or.inl ⟨hx,hy,rfl,rfl,?_⟩)⟩
        · rw [ht]; rfl
        · rw [ht] at w; exact ex.lowerForward k w
    | true =>
      have he := wrong_left_path hx hstock w
      subst y
      exact ⟨true,hstock,Or.inl ⟨rfl,rfl⟩⟩
  · cases r with
    | false =>
      have he := wrong_right_path hx hstock w
      subst y
      exact ⟨false,hstock,Or.inl ⟨rfl,rfl⟩⟩
    | true =>
      have hstart : x=right (n+1) := by cases x; simp_all [right,endpointStock]
      rw [hstart] at w
      have hu := ex.uniqueEndpoint _ _ _ (Or.inr rfl) w
      rcases hy with hy|hy
      · have ht := hu.1 hy
        refine ⟨false,?_,Or.inr (Or.inr ⟨hx,hy,rfl,rfl,?_⟩)⟩
        · rw [ht]; rfl
        · rw [ht] at w; exact ex.lowerBackward k w
      · have ht := hu.2 hy
        refine ⟨true,?_,Or.inl ⟨by omega,rfl⟩⟩
        rw [ht]; rfl

end HyperbolicBugma.RecursivePhysical
