import CellList
namespace HyperbolicBugma.CellList
open HyperbolicBugma.Game

theorem flat_read_absent {α : Type} (xs : List α) (f : α→List Object) {q : Nat} (a : Entity)
    (h : ∀ j∈xs,∀ o∈f j,o.1≠q) :
    (xs.flatMap f).foldl (readObj q) a=a := by
  apply read_absent
  intro o ho
  obtain ⟨j,hj,hv⟩:=List.mem_flatMap.mp ho
  exact h j hj o hv

theorem flat_read_single {α : Type} (xs : List α) (f : α→List Object) {i : α} {q : Nat} (a : Entity)
    (hn : xs.Nodup) (hi : i∈xs)
    (h : ∀ j∈xs,j≠i→∀ o∈f j,o.1≠q) :
    (xs.flatMap f).foldl (readObj q) a=(f i).foldl (readObj q) a := by
  classical
  induction xs generalizing a with
  | nil=>simp at hi
  | cons j xs ih=>
    have hnod:=List.nodup_cons.mp hn
    simp only [List.flatMap_cons,List.foldl_append]
    by_cases he:j=i
    · subst j
      exact flat_read_absent xs f _ (fun u hu=>h u (List.mem_cons_of_mem _ hu) (fun heb=>hnod.1 (heb ▸ hu)))
    · have hmem : i∈xs:=by rcases List.mem_cons.mp hi with hi|hi;exact False.elim (he hi.symm);exact hi
      rw [read_absent _ _ (h j (List.mem_cons_self ..) he)]
      exact ih _ hnod.2 hmem (fun u hu=>h u (List.mem_cons_of_mem _ hu))

theorem read_commute {xs ys : List Object} {q : Nat} (a : Entity)
    (h : ∀ o∈xs,∀ v∈ys,o.1≠v.1) :
    (xs++ys).foldl (readObj q) a=(ys++xs).foldl (readObj q) a := by
  classical
  simp only [List.foldl_append]
  by_cases hxs : ∃ o∈xs,o.1=q
  · obtain ⟨o,ho,he⟩:=hxs
    have hys : ∀ v∈ys,v.1≠q := by
      intro v hv hvq
      exact h o ho v hv (he.trans hvq.symm)
    rw [read_absent ys _ hys,read_absent ys _ hys]
  · have hn : ∀ o∈xs,o.1≠q := fun o ho he=>hxs ⟨o,ho,he⟩
    rw [read_absent xs _ hn,read_absent xs _ hn]

end HyperbolicBugma.CellList
