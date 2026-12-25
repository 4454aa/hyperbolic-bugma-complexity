import BandwidthSearch
namespace HyperbolicBugma.BandwidthDP

theorem flatmap_length_le {A B : Type} (xs : List A) (f : A→List B) (k : Nat)
    (h : ∀ a,(f a).length≤k) : (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    omega

theorem candidates_count {N w : Nat} (adj : Fin N→Fin N→Bool) (es : List (Entry N)) :
    (candidates adj w es).length≤es.length*N := by
  unfold candidates
  apply flatmap_length_le
  intro e
  have h:=List.length_filterMap_le (extendEntry adj w e) (List.finRange N)
  simpa using h

def tableCap (N w : Nat) := (N+1)^w*2^(2*w*w)

theorem tableCap_positive (N w : Nat) : 0<tableCap N w := by
  unfold tableCap
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))

theorem layers_count {N w k : Nat} (adj : Fin N→Fin N→Bool) (nb : Fin N→List (Fin N)) :
    (layers adj nb w k).length≤tableCap N w := by
  cases k with
  | zero=>have h:=tableCap_positive N w;simp [layers];omega
  | succ k=>exact choose_count nb (candidates adj w (layers adj nb w k))

/-- Number of examined vertex/candidate pairs, and a bound on the number
of comparisons used by the explicit universe scan in one DP layer.
Direct list scanning is sufficient; no hash-table complexity assumption
is used. -/
theorem one_layer_budget {N w k : Nat} (adj : Fin N→Fin N→Bool) (nb : Fin N→List (Fin N)) :
    (layers adj nb w k).length*N≤tableCap N w*N ∧
    (codeUniverse N w).length*(candidates adj w (layers adj nb w k)).length
      ≤tableCap N w*(tableCap N w*N) := by
  have h:=Nat.mul_le_mul_right N (layers_count (w:=w) (k:=k) adj nb)
  refine ⟨h,?_⟩
  rw [codeUniverse_length,←show tableCap N w=(N+1)^w*2^(2*w*w) from rfl]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (candidates_count adj _) h)

/-- For fixed bandwidth w the exact candidate-pair comparison budget
over at most N layers is polynomial in the number N of explicit
vertices. The constant is independent of the instance. -/
theorem total_comparison_polynomial (N w : Nat) :
    N*(tableCap N w*(tableCap N w*N))≤2^(4*w*w)*(N+1)^(2*w+2) := by
  unfold tableCap
  have h : N*N≤(N+1)^2:=by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  let A:=2^(2*w*w)
  let B:=(N+1)^w
  have hA:A*A=2^(4*w*w):=by
    unfold A
    rw [←Nat.pow_add]
    congr 1
    rw [←Nat.add_mul]
    congr 1
    omega
  have hB:B*B*(N+1)^2=(N+1)^(2*w+2):=by
    unfold B
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  change N*(B*A*(B*A*N))≤_
  calc
    N*(B*A*(B*A*N))=A*A*(B*B)*(N*N):=by ac_rfl
    _≤A*A*(B*B)*(N+1)^2:=Nat.mul_le_mul_left _ h
    _=A*A*(B*B*(N+1)^2):=by ac_rfl
    _=2^(4*w*w)*(N+1)^(2*w+2):=by rw [hA,hB]

end HyperbolicBugma.BandwidthDP
