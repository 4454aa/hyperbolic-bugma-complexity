import LongLockCore

namespace HyperbolicBugma.LongLockLogic
open HyperbolicBugma.Game HyperbolicBugma.LongLock
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses

def label (r : Stock) : Nat×Nat := (r.b,r.t)
def flip (a : Nat×Nat) (i : Nat) : Nat×Nat :=
  (if i%2=0 then 1-a.1 else a.1, if i%2=1 then 1-a.2 else a.2)

def allowed (a : Nat×Nat) (i : Nat) : Prop :=
  i/2=(if i%2=0 then a.1 else a.2) ∧ (i%2=1→a.1=1)

theorem legal_iff (r : Stock) (i : Nat) : legal r i=true ↔ allowed (label r) i := by
  simp [legal,allowed,label]
  omega

private theorem bind_some {A B : Type} {o : Option A} {f : A→Option B} {v : B}
    (h : o.bind f=some v) : ∃ a, o=some a ∧ f a=some v := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

private theorem strip_guard {A : Type} {c : Prop} [Decidable c] {o : Option A} {v : A}
    (h : (if c then none else o)=some v) : o=some v := by
  by_cases hc : c
  · rw [if_pos hc] at h
    contradiction
  · rwa [if_neg hc] at h

set_option maxHeartbeats 200000 in
theorem return_label {r t : Stock} {i j : Nat} {s : State}
    (h : returnedStock r i j s=some t) :
    (j=i ∧ label t=label r) ∨ (j=i^^^2 ∧ allowed (label r) i ∧ label t=flip (label r) i) := by
  unfold returnedStock at h
  obtain ⟨vh,_,h1⟩ := bind_some h
  rcases vh with ⟨v,vh⟩
  dsimp only at h1
  have h2 := strip_guard h1
  obtain ⟨eh,_,h3⟩ := bind_some h2
  rcases eh with ⟨e,eh⟩
  dsimp only at h3
  obtain ⟨ah,_,h4⟩ := bind_some h3
  rcases ah with ⟨a,ah⟩
  dsimp only at h4
  have h5 := strip_guard h4
  have h6 := strip_guard h5
  by_cases hij : i=j
  · subst j
    simp only [beq_self_eq_true,if_true,Option.some.injEq] at h6
    subst t
    exact Or.inl ⟨rfl,rfl⟩
  · simp only [beq_iff_eq,hij,if_false] at h6
    by_cases hlegal : (j != (i ^^^ 2) || i/2 != (if i%2=0 then r.b else r.t) ||
        (i%2=1 && r.b != 1))=true
    · rw [if_pos hlegal] at h6
      contradiction
    · rw [if_neg hlegal] at h6
      injection h6 with he
      subst t
      right
      simp [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at hlegal
      simp [label,flip,allowed]
      omega


end HyperbolicBugma.LongLockLogic
