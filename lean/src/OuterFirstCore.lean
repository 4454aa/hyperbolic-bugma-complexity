import Segments
import FastDistances
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.FastDistances HyperbolicBugma.Segments

/-- A first-visit projection only needs local simulation at ordinary
states. An exact return to the original state can be discarded, since
it is an earlier cut and no further useful first-visit segment may
continue through it. Winning is treated as a cut as well. -/
theorem project_outer_first_core {S : Type} {Live : S→Type}
    {code : {s : S}→Live s→Nat} {step : S→S→Prop} {cut Stop Win : S→Prop}
    {next : Nat→List Nat} {root terminal : Nat}
    (stopCut : ∀ {s},Stop s→cut s) (winCut : ∀ {s},Win s→cut s)
    (project : ∀ {s t : S} {i : Nat} (L : Live s), ¬cut s →
      Walk next root (code L) i → step s t →
      Stop t ∨ (∃ K : Live t,Walk next root (code K) (i+1)) ∨
        (Win t ∧ Walk next root terminal (i+1)))
    {s t : S} {k i : Nat} (P : First step cut s t k)
    (hs : ¬cut s) (L : Live s) (w : Walk next root (code L) i) :
    Stop t ∨ (∃ K : Live t,Walk next root (code K) (i+k) ∧ cut t) ∨
      (Win t ∧ Walk next root terminal (i+k)) := by
  induction P generalizing i with
  | hit h hc=>
    rcases project L hs w h with h|h|h
    · exact Or.inl h
    · obtain ⟨K,W⟩:=h
      exact Or.inr (Or.inl ⟨K,W,hc⟩)
    · exact Or.inr (Or.inr h)
  | @extend s u t k h nc P ih=>
    rcases project L hs w h with h|h|h
    · exact False.elim (nc (stopCut h))
    · obtain ⟨K,W⟩:=h
      have H:=ih nc K W
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H
    · exact False.elim (nc (winCut h.1))

end HyperbolicBugma.GlobalTransport
