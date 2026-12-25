import Std
namespace HyperbolicBugma.MemoLookup
variable {K V : Type} [BEq K] [LawfulBEq K] [Hashable K]

def Valid (f : K→V) (m : Std.HashMap K V) : Prop :=
  ∀ k v,m[k]?=some v→v=f k

def get (f : K→V) (m : Std.HashMap K V) (k : K) : V×Std.HashMap K V :=
  match m[k]? with
  | none=>let v:=f k; (v,m.insert k v)
  | some v=>(v,m)

theorem empty_valid (f : K→V) : Valid f (∅ : Std.HashMap K V) := by
  intro k v h
  simp at h

theorem get_spec {f : K→V} {m : Std.HashMap K V} (hm : Valid f m) (k : K) :
    (get f m k).1=f k ∧ Valid f (get f m k).2 := by
  unfold get
  cases he:m[k]? with
  | none=>
    simp only [he]
    refine ⟨by trivial,?_⟩
    intro q v hv
    rw [Std.HashMap.getElem?_insert] at hv
    by_cases h:k=q
    · subst q
      simpa using hv.symm
    · have h' : (k==q)=false:=beq_eq_false_iff_ne.mpr h
      simp [h'] at hv
      exact hm q v hv
  | some v=>
    simp only [he]
    exact ⟨hm k v he,hm⟩
end HyperbolicBugma.MemoLookup
