import ComponentDegree

namespace HyperbolicBugma.RankToOrder
open HyperbolicBugma.ComponentFlood HyperbolicBugma.BandwidthDP

/-- Compress an injective integer rank function to a contiguous
vertex ordering. Every rank span can only decrease. -/
def rankOrder {N : Nat} (key : Fin N→Nat) : List (Fin N) :=
  (List.finRange N).mergeSort (fun a b=>decide (key a≤key b))

theorem rankOrder_full {N : Nat} (key : Fin N→Nat) :
    ∀ u,u∈rankOrder key := by
  intro u
  exact (List.mergeSort_perm _ _).mem_iff.mpr (finRange_mem u)

theorem rankOrder_nodup {N : Nat} (key : Fin N→Nat) :
    (rankOrder key).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (finRange_nodup N)

theorem rankOrder_sorted {N : Nat} (key : Fin N→Nat) :
    List.Pairwise (fun a b=>key a≤key b) (rankOrder key) := by
  have H:=List.sorted_mergeSort (le:=fun a b=>decide (key a≤key b))
    (fun a b c h1 h2=>by have h1':=of_decide_eq_true h1;have h2':=of_decide_eq_true h2;exact decide_eq_true (Nat.le_trans h1' h2'))
    (fun a b=>by simp;omega) (List.finRange N)
  simpa [rankOrder] using H

theorem rankOrder_strict {N : Nat} (key : Fin N→Nat)
    (hinj : ∀ {a b},key a=key b→a=b) :
    List.Pairwise (fun a b=>key a<key b) (rankOrder key) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hle:=List.pairwise_iff_getElem.mp (rankOrder_sorted key) i j hi hj hij
  have hne:(rankOrder key)[i]≠(rankOrder key)[j] := by
    intro he
    have hopt:(rankOrder key)[i]?=(rankOrder key)[j]? := by
      rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,he]
    have hc:=List.getElem?_inj hi (rankOrder_nodup key) hopt
    omega
  have hneq:key (rankOrder key)[i]≠key (rankOrder key)[j] := fun he=>hne (hinj he)
  omega

theorem strict_index_gap {α : Type} (key : α→Nat) {xs : List α}
    (hs:List.Pairwise (fun a b=>key a<key b) xs) {i j : Nat}
    (hi:i<xs.length) (hj:j<xs.length) (hij:i≤j) :
    key xs[i]+j ≤ key xs[j]+i := by
  induction j generalizing i with
  | zero=>
    have he:i=0:=by omega
    subst i
    omega
  | succ j ih=>
    by_cases he:i=j+1
    · subst i;omega
    · have hle:i≤j:=by omega
      have hj':j<xs.length:=by omega
      have H:=ih hi hj' hle
      have hZ:=List.pairwise_iff_getElem.mp hs j (j+1) hj' hj (by omega)
      omega

theorem getElem_idxOf' {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (ha:a∈xs) : xs[xs.idxOf a]'(List.idxOf_lt_length ha)=a := by
  have H:=getOpt_idxOf ha
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length ha)] at H
  exact Option.some.inj H

theorem rankOrder_span {N w : Nat} (key : Fin N→Nat)
    (hinj : ∀ {a b},key a=key b→a=b) {u v : Fin N}
    (hspan:key u≤key v+w) :
    (rankOrder key).idxOf u≤(rankOrder key).idxOf v+w := by
  let xs:=rankOrder key
  change xs.idxOf u≤xs.idxOf v+w
  have hu:u∈xs:=rankOrder_full key u
  have hv:v∈xs:=rankOrder_full key v
  have hi:=List.idxOf_lt_length hu
  have hj:=List.idxOf_lt_length hv
  by_cases hle:xs.idxOf u≤xs.idxOf v
  · omega
  · have H:=strict_index_gap key (rankOrder_strict key hinj) hj hi (show xs.idxOf v≤xs.idxOf u from by omega)
    rw [getElem_idxOf' hu,getElem_idxOf' hv] at H
    omega

end HyperbolicBugma.RankToOrder
