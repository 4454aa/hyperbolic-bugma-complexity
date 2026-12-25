import RouteContraction

namespace HyperbolicBugma.BandwidthWindow
open HyperbolicBugma.RouteContraction

/-- Prefix condition used in the bandwidth-order dynamic program:
    before forgetting a vertex, all of its neighbors must already be
    placed.  At prefix length k the forgotten positions are < k-w. -/
def closedAt {V : Type} (adj : V→V→Prop) (pos : V→Nat) (w k : Nat) : Prop :=
  ∀ u v, pos u<k-w → adj u v → pos v<k

theorem bandwidth_iff_closure {V : Type} (adj : V→V→Prop) (pos : V→Nat) (w : Nat) :
    (∀ k, closedAt adj pos w k) ↔ (∀ u v, adj u v → pos v≤pos u+w) := by
  constructor
  · intro h u v hAdj
    have hh := h (pos u+w+1) u v (by omega) hAdj
    omega
  · intro h k u v hu hAdj
    have hh := h u v hAdj
    omega

/-- Adding one location needs to check only the one position that
    becomes forgotten, not the entire earlier prefix. -/
theorem append_check {V : Type} {adj : V→V→Prop} {pos : V→Nat} {w k : Nat}
    (h : closedAt adj pos w k)
    (last : ∀ u v, pos u=k-w → pos u<k+1-w → adj u v → pos v<k+1) :
    closedAt adj pos w (k+1) := by
  intro u v hu he
  by_cases hf : pos u<k-w
  · have hh := h u v hf he
    omega
  · exact last u v (by omega) hu he

variable {V : Type}

def Closed (adj : V→V→Prop) (window : List V) (placed : V→Bool) : Prop :=
  (∀ u, u∈window → placed u=true) ∧
    (∀ u v, placed u=true → u∉window → adj u v → placed v=true)

def Outside (adj : V→V→Prop) (window : List V) (u v : V) : Prop :=
  adj u v ∧ u∉window ∧ v∉window

theorem outside_edge_same {adj : V→V→Prop} {window : List V} {placed : V→Bool}
    (sym : ∀ {u v}, adj u v → adj v u)
    (h : Closed adj window placed) {u v : V} (he : Outside adj window u v) :
    placed u=placed v := by
  cases hu : placed u <;> cases hv : placed v <;> try rfl
  · have hh := h.2 v u hv he.2.2 (sym he.1)
    rw [hu] at hh
    contradiction
  · have hh := h.2 u v hu he.2.1 he.1
    rw [hv] at hh
    contradiction

/-- Every component of the graph with the window removed lies entirely
    on one side of the prefix. This includes arbitrary paths and cycles. -/
theorem outside_path_same {adj : V→V→Prop} {window : List V} {placed : V→Bool}
    (sym : ∀ {u v}, adj u v → adj v u)
    (h : Closed adj window placed) {u v : V} (r : Reach (Outside adj window) u v) :
    placed u=placed v := by
  induction r with
  | refl => rfl
  | snoc _ he ih => exact ih.trans (outside_edge_same sym h he)

/-- A path from outside to inside the window contains a first boundary
    edge, whose outside endpoint is reachable without touching the window. -/
theorem reach_or_boundary {adj : V→V→Prop} {window : List V} {u v : V}
    (hu : u∉window) (r : Reach adj u v) :
    (v∉window ∧ Reach (Outside adj window) u v) ∨
    ∃ a b, a∉window ∧ b∈window ∧ Reach (Outside adj window) u a ∧ adj a b := by
  induction r with
  | refl => exact Or.inl ⟨hu,Reach.refl _⟩
  | @snoc b c _ h ih =>
    rcases ih with ⟨hb,hr⟩|he
    · classical
      by_cases hc : c∈window
      · exact Or.inr ⟨b,c,hb,hc,hr,h⟩
      · exact Or.inl ⟨hc,Reach.snoc hr ⟨h,hb,hc⟩⟩
    · exact Or.inr he

theorem hit_boundary {adj : V→V→Prop} {window : List V} {u v : V}
    (hu : u∉window) (hv : v∈window) (r : Reach adj u v) :
    ∃ a b, a∉window ∧ b∈window ∧ Reach (Outside adj window) u a ∧ adj a b := by
  rcases reach_or_boundary hu r with h|h
  · exact False.elim (h.1 hv)
  · exact h

/-- Instead of explicitly computing components, a state may be encoded
    by the membership of all neighbors of the ordered window. This is a
    redundant but equally short encoding (at most 2w² bits). -/
def boundaryList (window : List V) (neighbors : V→List V) : List V :=
  window.flatMap neighbors

def signature (window : List V) (neighbors : V→List V) (placed : V→Bool) : List Bool :=
  (boundaryList window neighbors).map placed

theorem map_eq_agree {A B : Type} {xs : List A} {f g : A→B}
    (h : xs.map f=xs.map g) {a : A} (hm : a∈xs) : f a=g a := by
  induction xs with
  | nil => simp at hm
  | cons b bs ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h.1
    · exact ih h.2 hm

/-- Equality of compressed state encodings implies equality of the
    *entire* placed set on a connected component. Thus merging DP states
    by this bounded-size signature loses no information. -/
theorem signature_determines_placed {adj : V→V→Prop} {window : List V}
    {neighbors : V→List V} {p q : V→Bool}
    (sym : ∀ {u v}, adj u v→adj v u)
    (hnb : ∀ u v, adj u v→v∈neighbors u)
    (connected : ∀ u, ∃ z, z∈window ∧ Reach adj u z)
    (hp : Closed adj window p) (hq : Closed adj window q)
    (hs : signature window neighbors p=signature window neighbors q) :
    p=q := by
  funext u
  classical
  by_cases hu : u∈window
  · rw [hp.1 u hu,hq.1 u hu]
  · obtain ⟨z,hz,hr⟩ := connected u
    obtain ⟨a,b,ha,hb,hr',he⟩ := hit_boundary hu hz hr
    have hp' := outside_path_same sym hp hr'
    have hq' := outside_path_same sym hq hr'
    have hm : a∈boundaryList window neighbors := by
      unfold boundaryList
      exact List.mem_flatMap.mpr ⟨b,hb,hnb b a (sym he)⟩
    have h' := map_eq_agree hs hm
    exact hp'.trans (h'.trans hq'.symm)

theorem boundary_length (window : List V) (neighbors : V→List V) (degree : Nat)
    (hdeg : ∀ v, (neighbors v).length≤degree) :
    (boundaryList window neighbors).length≤window.length*degree := by
  induction window with
  | nil => simp [boundaryList]
  | cons v vs ih =>
    have hv:=hdeg v
    simp [boundaryList,List.flatMap_cons,List.length_append,Nat.add_mul] at *
    omega

theorem signature_length (window : List V) (neighbors : V→List V)
    (p : V→Bool) (w : Nat)
    (hw : window.length≤w) (hd : ∀ v, (neighbors v).length≤2*w) :
    (signature window neighbors p).length≤2*w*w := by
  have h := boundary_length window neighbors (2*w) hd
  have hmul := Nat.mul_le_mul_right (2*w) hw
  have he : w*(2*w)=2*w*w := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at hmul
  simpa [signature] using Nat.le_trans h hmul

/-- The structural graph indeed has degree at most 2w if its location
    order is injective and all edge spans are bounded by w. This statement
    exposes the candidate slots even without materializing a degree list. -/
theorem neighbor_position {adj : V→V→Prop} {pos : V→Nat} {w : Nat}
    (hi : ∀ {u v}, pos u=pos v→u=v) (loopless : ∀ u, ¬adj u u)
    (hspan : ∀ u v, adj u v→pos u≤pos v+w ∧ pos v≤pos u+w)
    {u v : V} (he : adj u v) :
    pos u-w≤pos v ∧ pos v≤pos u+w ∧ pos v≠pos u := by
  have h := hspan u v he
  refine ⟨by omega,h.2,?_⟩
  intro heq
  have huv := hi heq
  subst v
  exact loopless u he

end HyperbolicBugma.BandwidthWindow
