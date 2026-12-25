import ThinNetwork
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.FastDistances

/-- One multi-source closure covers every transport root. The 64
individual shortest-path searches are unnecessary for checking
shared action-safety invariants. -/
def rootFirst (T : ThinNetwork) (root : Nat) : List Nat :=
  ((baseAt T T.ports[root]!).filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd

def nextUnion (T : ThinNetwork) (u : Nat) : List Nat :=
  if u==sp T then (List.range T.ports.size).flatMap (rootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (baseAt T u).map Prod.snd

theorem root_edges_subset {T : ThinNetwork} {root u v : Nat} (hr : root<T.ports.size)
    (h : v∈nextThin T root u) : v∈nextUnion T u := by
  unfold nextThin at h
  unfold nextUnion
  by_cases hu : u=sp T
  · simp only [hu,beq_self_eq_true,if_true] at h ⊢
    apply List.mem_flatMap.mpr
    exact ⟨root,List.mem_range.mpr hr,h⟩
  · simp only [hu,beq_iff_eq,if_false] at h ⊢
    by_cases hc : (decide (u≥sp T) || T.cut[u/4]!.isSome)=true
    · simp [hc] at h
    · simp only [hc,if_false,Bool.false_eq_true] at h ⊢
      exact (List.mem_filter.mp h).1

theorem root_walk_subset {T : ThinNetwork} {root u v k : Nat} (hr : root<T.ports.size)
    (h : Walk (nextThin T root) u v k) : Walk (nextUnion T) u v k := by
  induction h with
  | nil u=>exact Walk.nil u
  | cons he _ ih=>exact Walk.cons (root_edges_subset hr he) ih

def unionTable (T : ThinNetwork) : Table :=
  generate (sp T+2) (sp T) (nextUnion T)

def unionChecked (T : ThinNetwork) : Bool := check (unionTable T) (sp T) (nextUnion T)

theorem union_covers_root {T : ThinNetwork} {root v k : Nat} (hr : root<T.ports.size)
    (hc : unionChecked T=true)
    (h : Walk (nextThin T root) (sp T) v k) :
    present (unionTable T) v=true := by
  have hw:=root_walk_subset hr h
  have h0 : lookup (unionTable T) (sp T)=some ⟨0,sp T⟩ := by
    unfold unionChecked check at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1
  obtain ⟨b,hb,_⟩:=walk_bound hc hw h0
  simp [present,hb]

/-- Even if an alternate empty-graph edge is a phantom edge near the
goal, it only enlarges this checked union, never excludes an actual
reachable pose. -/
theorem cover_safety {T : ThinNetwork} {P : Nat→Bool}
    (hc : unionChecked T=true)
    (hP : (List.range (unionTable T).size).all (fun u=>!(present (unionTable T) u) || P u)=true)
    {root u k : Nat} (hr : root<T.ports.size)
    (hw : Walk (nextThin T root) (sp T) u k) : P u=true := by
  have hp:=union_covers_root hr hc hw
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
  have hb:=lookup_bound ha
  have H := List.all_eq_true.mp hP u (List.mem_range.mpr hb)
  simpa [hp] using H

end HyperbolicBugma.GlobalTransport.Thin
