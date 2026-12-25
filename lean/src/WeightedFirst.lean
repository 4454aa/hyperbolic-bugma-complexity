import Segments
namespace HyperbolicBugma.Segments
variable {S : Type} {edge : S→S→Nat→Prop} {cut : S→Prop}
inductive WFirst (edge : S→S→Nat→Prop) (cut : S→Prop) : S→S→Nat→Prop where
  | hit {s t k} : edge s t k → cut t → WFirst edge cut s t k
  | extend {s u t k l} : edge s u k → ¬cut u → WFirst edge cut u t l → WFirst edge cut s t (k+l)

inductive WVisits (edge : S→S→Nat→Prop) (cut : S→Prop) : S→S→Nat→Prop where
  | nil (s) : cut s → WVisits edge cut s s 0
  | cons {s u t k l} : WFirst edge cut s u k → WVisits edge cut u t l → WVisits edge cut s t (k+l)

theorem weighted_factor {s t : S} {k : Nat} (w : WPath edge s t k) (ht : cut t) : WVisits edge cut s t k := by
  classical
  induction w with
  | nil => exact WVisits.nil _ ht
  | @cons a b c m n h _ ih =>
    have vv:=ih ht
    by_cases hb : cut b
    · exact WVisits.cons (WFirst.hit h hb) vv
    · cases vv with
      | nil h => contradiction
      | cons h' rest =>
        simpa [Nat.add_assoc] using WVisits.cons (WFirst.extend h hb h') rest

theorem wfirst_path {s t : S} {k : Nat} (w : WFirst edge cut s t k) : WPath edge s t k := by
  induction w with
  | hit h _ => simpa using WPath.cons h (WPath.nil _)
  | extend h _ _ ih => exact WPath.cons h ih

/-- Relational (as opposed to functional) projection of weighted first returns,
allowing a local hidden state at a cut. -/
theorem weighted_project {A : Type} {rel : A→S→Prop} {targetEdge : A→A→Nat→Prop}
    {good : A→Prop} (proj : ∀ {a s t k}, good a→rel a s→WFirst edge cut s t k →
      ∃ b c,good b ∧ rel b t ∧ WPath targetEdge a b c ∧ c≤k)
    {a : A} {s t : S} {k : Nat} (w : WVisits edge cut s t k)
    (ha : good a) (hs : rel a s) :
    ∃ b c,good b ∧ rel b t ∧ WPath targetEdge a b c ∧ c≤k := by
  induction w generalizing a with
  | nil => exact ⟨a,0,ha,hs,WPath.nil _,by omega⟩
  | cons h _ ih =>
    obtain ⟨b,c,hb,hrel,hw,hc⟩ := proj ha hs h
    obtain ⟨d,e,hd,hreld,hw',he⟩ := ih hb hrel
    exact ⟨d,c+e,hd,hreld,wpath_append hw hw',by omega⟩

end HyperbolicBugma.Segments
