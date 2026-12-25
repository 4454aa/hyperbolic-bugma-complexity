import TransportProof
namespace HyperbolicBugma.GlobalTransport

/-- The actual complete four-layer audit implies existence of a reconstructed
network, the precise independently verified 290-trip list, and all 60712
owned nonterminal poses. -/
theorem checked_network (h : allChecked=true) :
    ∃ T, network=some T ∧ ∃ rs own, auditAll T=some (rs,own) ∧
      sameTrip rs expected=true ∧ (own.filter Option.isSome).size=60712 := by
  unfold allChecked at h
  cases hn : network with
  | none=>simp [hn] at h
  | some T=>
    cases ha : auditAll T with
    | none=>simp [hn,ha] at h
    | some z=>
      rcases z with ⟨rs,own⟩
      have hh : sameTrip rs expected=true ∧ (own.filter Option.isSome).size=60712 := by
        simpa [hn,ha,Bool.and_eq_true] using h
      exact ⟨T,rfl,rs,own,ha,hh⟩

theorem sameTrip_members {xs ys : List Trip} (h : sameTrip xs ys=true) (a : Trip) : a∈xs ↔ a∈ys := by
  simp only [sameTrip,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at h
  exact ⟨h.1.2 a,h.2 a⟩

end HyperbolicBugma.GlobalTransport
