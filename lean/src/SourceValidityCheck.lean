import GadgetEncoding
import SourceOrderRecovery
namespace HyperbolicBugma.SourceValidityCheck
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding
open HyperbolicBugma.SourceOrderRecovery HyperbolicBugma.StripLayout
set_option maxHeartbeats 300000

def portOK (S:Instance) (p:Port) : Bool :=
  match S.devices[p.block]? with
  | some (.lock _) => true
  | some .branch => decide (p.side.val<3)
  | none=>false

theorem portOK_spec (S:Instance) (p:Port) :
    portOK S p=true ↔ validPort S p := by
  unfold portOK validPort isLock isBranch
  cases h:S.devices[p.block]? with
  | none=>simp [h]
  | some d=>cases d <;> simp [h]

def directed (S:Instance) : List (Port×Port) := S.matching ++ S.matching.map Prod.swap

theorem directed_spec {S:Instance} {p q:Port} :
    (p,q)∈directed S ↔ matched S p q := by
  unfold directed matched
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro (h|⟨⟨a,b⟩,h,he⟩)
    · exact Or.inl h
    · simp [Prod.swap] at he
      obtain ⟨rfl,rfl⟩:=he
      exact Or.inr h
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨(q,p),h,rfl⟩

def validOK (S:Instance) : Bool :=
  portOK S S.start && portOK S S.goal &&
  (directed S).all (fun p=>portOK S p.1 && portOK S p.2 && decide (p.1≠p.2)) &&
  (directed S).all (fun p=>
    (directed S).all (fun q=>decide (p.1=q.1 → p.2=q.2)))

theorem validOK_spec (S:Instance) : validOK S=true ↔ Valid S := by
  unfold validOK
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,portOK_spec]
  constructor
  · rintro ⟨⟨⟨hs,hg⟩,hm⟩,hu⟩
    refine ⟨hs,hg,?_,?_⟩
    · intro p q h
      simpa only [and_assoc] using hm (p,q) (directed_spec.mpr h)
    · intro p q r hp hq
      exact hu (p,q) (directed_spec.mpr hp) (p,r) (directed_spec.mpr hq) rfl
  · intro h
    exact ⟨⟨⟨h.start,h.goal⟩,fun p hp=>by simpa only [and_assoc] using h.matching_valid (directed_spec.mp hp)⟩,
      fun p hp q hq he=>by
        rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
        simp only at he ⊢
        subst c
        exact h.matching_unique (directed_spec.mp hp) (directed_spec.mp hq)⟩

def sourceOK (S:Instance) : Bool := validOK S && decide ((endpointList S).Nodup)

theorem sourceOK_spec (S:Instance) : sourceOK S=true ↔ Valid S ∧ (endpointList S).Nodup := by
  simp [sourceOK,validOK_spec]

end HyperbolicBugma.SourceValidityCheck
