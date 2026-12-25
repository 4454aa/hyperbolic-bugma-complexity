import FastDistances
namespace HyperbolicBugma.FastDistances

/-- A local chart need not be globally onto. Exact outgoing-neighbor equality
on the certified, reachable part suffices for paths in both directions.
Every path from the new root stays in the chart. -/
theorem walk_chart_forward {next target : Nat→List Nat} {f : Nat→Nat} {S : Nat→Prop}
    (closed : ∀ u, S u→∀ v∈next u,S v)
    (hs : ∀ u,S u→target (f u)=(next u).map f)
    {u v k : Nat} (hu : S u) (w : Walk next u v k) :
    S v ∧ Walk target (f u) (f v) k := by
  induction w with
  | nil=>exact ⟨hu,Walk.nil _⟩
  | @cons u v w k he tail ih=>
    have hv:=closed _ hu _ he
    obtain ⟨hw,g⟩:=ih hv
    refine ⟨hw,Walk.cons ?_ g⟩
    rw [hs _ hu]
    exact List.mem_map.mpr ⟨v,he,rfl⟩

theorem walk_chart_reflect {next target : Nat→List Nat} {f : Nat→Nat} {S : Nat→Prop}
    (closed : ∀ u, S u→∀ v∈next u,S v)
    (hs : ∀ u,S u→target (f u)=(next u).map f)
    {u v k : Nat} (hu : S u) (w : Walk target (f u) v k) :
    ∃ a,S a ∧ f a=v ∧ Walk next u a k := by
  induction k generalizing u v with
  | zero=>
    cases w
    exact ⟨u,hu,rfl,Walk.nil _⟩
  | succ k ih=>
    cases w with
    | cons he tail=>
      rw [hs _ hu] at he
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp he
      have hbc:=closed _ hu _ hb
      obtain ⟨a,ha,he,wa⟩:=ih hbc tail
      exact ⟨a,ha,he,Walk.cons hb wa⟩

theorem checked_present_root {T : Table} {root : Nat} {next : Nat→List Nat}
    (h : check T root next=true) : present T root=true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  simp [present,h.1]

theorem checked_present_closed {T : Table} {root : Nat} {next : Nat→List Nat}
    (h : check T root next=true) : ∀ u,present T u=true→∀ v∈next u,present T v=true := by
  intro u hu v hv
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hu
  have he:=slot_checked h ha
  simp only [checkAt,ha,Bool.and_eq_true] at he
  have hh:=List.all_eq_true.mp he.1 v hv
  unfold checkEdge at hh
  split at hh
  · contradiction
  · rename_i b hb
    simp [present,hb]

/-- A distance certificate transfers to a strictly equivalent local chart
even though the new global graph can have a different size. -/
theorem checked_chart_distance {T : Table} {root : Nat} {next target : Nat→List Nat} {f : Nat→Nat}
    (h : check T root next=true)
    (hm : ∀ u,present T u=true→target (f u)=(next u).map f)
    {v : Nat} (hinj : ∀ u,present T u=true→f u=f v→u=v)
    {a : Label} (ha : lookup T v=some a) :
    Walk target (f root) (f v) a.cost ∧ ∀ k, Walk target (f root) (f v) k→a.cost≤k := by
  have hr:=checked_present_root h
  have hc:=checked_present_closed h
  have hdist:=exact_distance h ha
  refine ⟨(walk_chart_forward hc hm hr hdist.1).2,?_⟩
  intro k wk
  obtain ⟨b,hb,he,w⟩:=walk_chart_reflect hc hm hr wk
  have hv:=hinj b hb he
  subst b
  exact hdist.2 k w

theorem checked_chart_unreachable {T : Table} {root : Nat} {next target : Nat→List Nat} {f : Nat→Nat}
    (h : check T root next=true)
    (hm : ∀ u,present T u=true→target (f u)=(next u).map f)
    {v : Nat} (hinj : ∀ u,present T u=true→f u=f v→u=v)
    (ha : lookup T v=none) : ∀ k, ¬Walk target (f root) (f v) k := by
  intro k wk
  obtain ⟨b,hb,he,_⟩:=walk_chart_reflect (checked_present_closed h) hm (checked_present_root h) wk
  have hv:=hinj b hb he
  subst b
  simp [present,ha] at hb

end HyperbolicBugma.FastDistances
