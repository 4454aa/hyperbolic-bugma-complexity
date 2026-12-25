import BandwidthOrderComplete
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.RouteContraction HyperbolicBugma.BandwidthDP
set_option maxHeartbeats 1000000

def marked {N : Nat} (p : Fin N→Bool) := (List.finRange N).filter p

def expand {N : Nat} (adj : Fin N→Fin N→Bool) (s : List (Fin N)) : List (Fin N) :=
  marked (fun v=>s.contains v || s.any (fun u=>adj u v))

def flood {N : Nat} (adj : Fin N→Fin N→Bool) : Nat→List (Fin N)→List (Fin N)
  | 0,s=>s
  | k+1,s=>flood adj k (expand adj s)

def component {N : Nat} (adj : Fin N→Fin N→Bool) (r : Fin N) : List (Fin N) :=
  flood adj N (marked (fun v=>v==r))

def closed {N : Nat} (adj : Fin N→Fin N→Bool) (s : List (Fin N)) : Prop :=
  ∀ u∈s,∀ v,adj u v=true→v∈s

theorem mem_marked {N : Nat} {p : Fin N→Bool} {v : Fin N} :
    v∈marked p ↔ p v=true := by simp [marked,finRange_mem]

theorem mem_expand {N : Nat} {adj : Fin N→Fin N→Bool} {s : List (Fin N)} {v : Fin N} :
    v∈expand adj s ↔ v∈s ∨ ∃ u∈s,adj u v=true := by
  simp [expand,mem_marked,List.any_eq_true]

theorem marked_bound {N : Nat} (p : Fin N→Bool) : (marked p).length≤N := by
  unfold marked
  have H : (List.filter p (List.finRange N)).Sublist (List.finRange N) := List.filter_sublist
  simpa using H.length_le

theorem len_filter_mono {A : Type} (xs : List A) (p q : A→Bool)
    (h : ∀ a∈xs,p a=true→q a=true) : (xs.filter p).length≤(xs.filter q).length := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have ht:=ih (fun b hb=>h b (by simp [hb]))
    have hh:=h a (by simp)
    cases hp:p a <;> cases hq:q a <;> simp_all <;> omega

theorem len_filter_strict {A : Type} (xs : List A) (p q : A→Bool)
    (h : ∀ a∈xs,p a=true→q a=true) {a : A} (ha : a∈xs) (hp : p a=false) (hq : q a=true) :
    (xs.filter p).length<(xs.filter q).length := by
  induction xs with
  | nil=>simp at ha
  | cons b xs ih=>
    have ht : ∀ c∈xs,p c=true→q c=true:=fun c hc=>h c (by simp [hc])
    have hb:=h b (by simp)
    rcases List.mem_cons.mp ha with h'|ha'
    · subst b
      have H:=len_filter_mono xs p q ht
      simp [hp,hq]
      omega
    · have H:=ih ht ha'
      cases hpb:p b <;> cases hqb:q b <;> simp_all <;> omega

theorem expand_strict {N : Nat} {adj : Fin N→Fin N→Bool} {p : Fin N→Bool}
    (hn : ¬closed adj (marked p)) : (marked p).length<(expand adj (marked p)).length := by
  have H : ∃ u∈marked p,∃ v,adj u v=true ∧ v∉marked p := by
    classical
    apply Classical.byContradiction
    intro h
    apply hn
    intro u hu v hv
    apply Classical.byContradiction
    intro hnv
    exact h ⟨u,hu,v,hv,hnv⟩
  obtain ⟨u,hu,v,hv,hnot⟩:=H
  unfold expand marked
  apply len_filter_strict (List.finRange N) p _
    (fun a _ ha=>by have hh : a∈marked p:=mem_marked.mpr ha; simp [marked] at hh; simp [hh])
    (finRange_mem v)
  · cases he:p v <;> simp_all [mem_marked]
  · have he : ((List.finRange N).filter p).any (fun x=>adj x v)=true :=
      List.any_eq_true.mpr ⟨u,hu,hv⟩
    simp [he]

theorem closed_expand {N : Nat} {adj : Fin N→Fin N→Bool} {s : List (Fin N)}
    (h : closed adj s) : closed adj (expand adj s) := by
  intro u hu v hv
  have hus:u∈s := (mem_expand.mp hu).elim id (fun ⟨a,ha,he⟩=>h a ha u he)
  exact mem_expand.mpr (Or.inl (h u hus v hv))

theorem flood_closed {N : Nat} {adj : Fin N→Fin N→Bool} {s : List (Fin N)}
    (h : closed adj s) (k : Nat) : closed adj (flood adj k s) := by
  induction k generalizing s with
  | zero=>exact h
  | succ k ih=>exact ih (closed_expand h)

theorem flood_budget {N : Nat} (adj : Fin N→Fin N→Bool) (k : Nat)
    (p : Fin N→Bool) (hb : N≤(marked p).length+k) : closed adj (flood adj k (marked p)) := by
  induction k generalizing p with
  | zero=>
    change closed adj (marked p)
    classical
    apply Classical.byContradiction
    intro hn
    have hs:=expand_strict (adj:=adj) hn
    have hbound:=marked_bound (fun v=> (marked p).contains v || (marked p).any (fun u=>adj u v))
    change (expand adj (marked p)).length≤N at hbound
    omega
  | succ k ih=>
    by_cases h : closed adj (marked p)
    · exact flood_closed h (k+1)
    · have hs:=expand_strict (adj:=adj) h
      exact ih (fun v=>(marked p).contains v || (marked p).any (fun u=>adj u v)) (by change N≤(expand adj (marked p)).length+k;omega)

theorem flood_preserves {N : Nat} (adj : Fin N→Fin N→Bool) (k : Nat)
    {s : List (Fin N)} {v : Fin N} (h : v∈s) : v∈flood adj k s := by
  induction k generalizing s with
  | zero=>exact h
  | succ k ih=>exact ih (mem_expand.mpr (Or.inl h))

theorem flood_sound {N : Nat} (adj : Fin N→Fin N→Bool) (r : Fin N) (k : Nat)
    {s : List (Fin N)} (h : ∀ v∈s,Reach (fun u v=>adj u v=true) r v) :
    ∀ v∈flood adj k s,Reach (fun u v=>adj u v=true) r v := by
  induction k generalizing s with
  | zero=>exact h
  | succ k ih=>
    apply ih
    intro v hv
    rcases mem_expand.mp hv with hs|⟨u,hu,he⟩
    · exact h v hs
    · exact Reach.snoc (h u hu) he

theorem component_exact {N : Nat} (adj : Fin N→Fin N→Bool) (r v : Fin N) :
    v∈component adj r ↔ Reach (fun u v=>adj u v=true) r v := by
  constructor
  · apply flood_sound
    intro u hu
    have he:u=r:=by simpa [mem_marked] using hu
    subst u
    exact Reach.refl _
  · intro h
    have hc:closed adj (component adj r):=flood_budget adj N _ (by omega)
    have hr : r∈component adj r:=flood_preserves adj N (mem_marked.mpr (by simp))
    induction h with
    | refl=>exact hr
    | snoc _ he ih=>exact hc _ ih _ he
end HyperbolicBugma.ComponentFlood
