import Std
namespace HyperbolicBugma.GlobalTransport

/-- The finite direction classifier is exhaustive without any assumptions
about geometry or a simulated action. Its seven cases are entirely
Boolean; the subsequent proof interprets their exact world predicates. -/
theorem outer_logic
    (a gp ga fp fa q eq d0 b eb fb fc ec fq full : Bool)
    (h : (if !(a && gp && ga) then true
          else if !(fp && fa) then false
          else if !q then true
          else if eq then true
          else if d0 then !b || eb || (fb && (fc || ec))
          else if !b then fq
          else full)=true) :
    (a=false ∨ gp=false ∨ ga=false) ∨
    q=false ∨ eq=true ∨
    (d0=true ∧ (b=false ∨ eb=true)) ∨
    (d0=false ∧ fq=true ∧ b=false) ∨
    (d0=true ∧ b=true ∧ fb=true ∧ (fc=true ∨ ec=true)) ∨ full=true := by
  split at h
  · rename_i H
    apply Or.inl
    cases a <;> cases gp <;> cases ga <;> simp_all
  · split at h
    · contradiction
    · split at h
      · rename_i H
        exact Or.inr (Or.inl (by simpa using H))
      · split at h
        · rename_i H
          exact Or.inr (Or.inr (Or.inl H))
        · split at h
          · rename_i Hd
            simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
            rcases h with (H|H)|H
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Hd,Or.inl H⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Hd,Or.inr H⟩)))
            · cases hb:b with
              | false=>exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Hd,Or.inl rfl⟩)))
              | true=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Hd,rfl,H.1,H.2⟩)))))
          · rename_i Hd
            have hd:d0=false:=by
              cases he:d0 with
              | false=>rfl
              | true=>exact False.elim (Hd he)
            split at h
            · rename_i Hb
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd,h,by simpa using Hb⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
end HyperbolicBugma.GlobalTransport
