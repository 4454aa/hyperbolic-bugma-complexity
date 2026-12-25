import RecursiveProjection
namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

def ChildPaths (n c : Nat) : Prop :=
  n≠0 → WPath (@Edge n) (left n) (right n) c ∧ WPath (@Edge n) (right n) (left n) c

theorem macro_edge_lift {n c : Nat} (paths : ChildPaths n c)
    {a b : MacroTransport.Node} {k : Nat} (ha : a.p<10)
    (he : MacroTransport.edge (n==0) c a b k) :
    WPath (@Edge (n+1)) (macroState n a) (macroState n b) k := by
  obtain ⟨e,hem,rfl,rfl⟩ := he
  simp only [MacroTransport.next,List.mem_append] at hem
  rcases hem with (hwire|hlock)|hchild
  · obtain ⟨z,hz,hmap⟩ := List.mem_filterMap.mp hwire
    rcases z with ⟨p,q,d⟩
    by_cases hp : a.p=p
    · subst p
      simp at hmap
      subst e
      have hx : Edge (macroState n a) (macroState n {a with p:=q}) d :=
        Edge.wire a.u a.v (endpointStock n a.right) hz
      simpa using WPath.cons hx (WPath.nil _)
    · simp [hp] at hmap
  · cases hcross : MacroTransport.parentCross a with
    | none => simp [hcross] at hlock
    | some z =>
      rcases z with ⟨b,d⟩
      simp [hcross] at hlock
      subst e
      have heq : (⟨a.p,a.u,a.v,a.right⟩ : MacroTransport.Node)=a := by cases a; rfl
      have hp := parentCross_ports (show MacroTransport.parentCross ⟨a.p,a.u,a.v,a.right⟩=some (b,d) by simpa [heq] using hcross)
      have hzero := parentCross_update_side (show MacroTransport.parentCross ⟨a.p,a.u,a.v,a.right⟩=some (b,d) by simpa [heq] using hcross) false
      have hh : Edge (⟨a.p,.layer a.u a.v (endpointStock n a.right)⟩ : State (n+1))
          ⟨b.p,.layer b.u b.v (endpointStock n a.right)⟩ d := @Edge.lock n a.p a.u a.v {b with right:=false} d _ hzero
      simpa [macroState,portCode_lt8 hp.1,portCode_lt8 hp.2.1,hp.2.2,endpointStock] using WPath.cons hh (WPath.nil _)
  · by_cases hn : n=0
    · simp [hn] at hchild
    · simp only [beq_iff_eq,hn,if_false] at hchild
      by_cases hf : (a.p==8 && !a.right)=true
      · have hfa : a.p=8 ∧ a.right=false := by simpa using hf
        simp [hf,hfa.1,hfa.2] at hchild
        subst e
        have w := child_path_lift a.u a.v (paths hn).1
        simpa [macroState,childLift,left,right,portCode,hfa.1,hfa.2] using w
      · simp only [hf,if_false] at hchild
        by_cases hb : (a.p==9 && a.right)=true
        · have hba : a.p=9 ∧ a.right=true := by simpa using hb
          simp [hb,hba.1,hba.2] at hchild
          subst e
          have w := child_path_lift a.u a.v (paths hn).2
          simpa [macroState,childLift,left,right,portCode,hba.1,hba.2] using w
        · simp [hb] at hchild

theorem macro_lift {n c : Nat} (paths : ChildPaths n c)
    {a b : MacroTransport.Node} {k : Nat} (ha : a.p<10)
    (w : WPath (MacroTransport.edge (n==0) c) a b k) :
    WPath (@Edge (n+1)) (macroState n a) (macroState n b) k := by
  induction w with
  | nil => exact WPath.nil _
  | cons h _ ih =>
    exact wpath_append (macro_edge_lift paths ha h) (ih (MacroTransport.reverse_edge ha h).1)

theorem composed_lower_forward {n c : Nat} (ci : ChildInterface n c) {k : Nat}
    (w : WPath (@Edge (n+1)) (left (n+1)) (right (n+1)) k) :
    (if n=0 then 3422 else 20366+2*c)≤k := by
  have ha : MacroTransport.start.p<10 := by decide
  obtain ⟨b,k',hb,ht,hw,hcost⟩ := macro_projection ci ha (macro_start n).symm (Or.inl (by simp [right,left])) w
  have he : b.p=5 := code_eq_local hb (by decide) ((congrArg State.port ht).symm.trans rfl)
  have hf : b=MacroTransport.finish := (MacroTransport.from_either_unique (Or.inl rfl) hw).2.2 he
  subst b
  cases n with
  | zero =>
    have h := MacroTransport.bottom_lower hw
    simp; omega
  | succ n =>
    have h := MacroTransport.parent_lower hw
    simp; omega

theorem composed_lower_backward {n c : Nat} (ci : ChildInterface n c) {k : Nat}
    (w : WPath (@Edge (n+1)) (right (n+1)) (left (n+1)) k) :
    (if n=0 then 3422 else 20366+2*c)≤k := by
  have ha : MacroTransport.finish.p<10 := by decide
  obtain ⟨b,k',hb,ht,hw,hcost⟩ := macro_projection ci ha (macro_finish n).symm (Or.inl (by simp [right,left])) w
  have he : b.p=1 := code_eq_local hb (by decide) ((congrArg State.port ht).symm.trans rfl)
  have hf : b=MacroTransport.start := (MacroTransport.from_either_unique (Or.inr rfl) hw).2.1 he
  subst b
  have hr := (MacroTransport.reverse_walk ha hw).2
  cases n with
  | zero =>
    have h := MacroTransport.bottom_lower hr
    simp; omega
  | succ n =>
    have h := MacroTransport.parent_lower hr
    simp; omega

theorem composed_exact (n c : Nat) (ci : ChildInterface n c) (paths : ChildPaths n c) :
    Exact (n+1) (if n=0 then 3422 else 20366+2*c) := by
  have ha : MacroTransport.start.p<10 := by decide
  have hb : MacroTransport.finish.p<10 := by decide
  have w : WPath (MacroTransport.edge (n==0) c) MacroTransport.start MacroTransport.finish
      (if n=0 then 3422 else 20366+2*c) := by
    cases n with
    | zero => exact MacroTransport.bottom_witness c
    | succ n => exact MacroTransport.parent_witness c
  have wr := (MacroTransport.reverse_walk ha w).2
  refine ⟨?_,?_,fun k h=>composed_lower_forward ci h,fun k h=>composed_lower_backward ci h,
    fun _ _ _ hs h=>macro_endpoint ci hs h⟩
  · simpa [macro_start,macro_finish] using macro_lift paths ha w
  · simpa [macro_start,macro_finish] using macro_lift paths hb wr

def cost : Nat→Nat
  | 0=>0
  | 1=>3422
  | n+2=>20366+2*cost (n+1)

theorem cost_rec (n : Nat) : cost (n+1)=(if n=0 then 3422 else 20366+2*cost n) := by cases n <;> rfl

/-- Exact shortest paths in the actual recursively wired regular cut graph,
including every permitted transport alternative, backward crossing and
child excursion (not merely the prescribed itinerary). -/
theorem recursive_exact (n : Nat) : Exact (n+1) (cost (n+1)) := by
  induction n with
  | zero => exact composed_exact 0 0 (interface_zero 0) (fun h=>False.elim (h rfl))
  | succ n ih =>
    rw [cost_rec]
    exact composed_exact (n+1) (cost (n+1)) (interface_of_exact ih) (fun _=>⟨ih.forward,ih.backward⟩)

theorem cost_closed (n : Nat) : cost (n+1)+20366=11894*2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [cost_rec]
    simp only [Nat.succ_ne_zero,if_false,Nat.pow_succ] at *
    omega

theorem recursive_optimum (n : Nat) :
    (∃ k, WPath (@Edge (n+1)) (left (n+1)) (right (n+1)) k ∧ k+20366=11894*2^(n+1)) ∧
    ∀ k, WPath (@Edge (n+1)) (left (n+1)) (right (n+1)) k → 11894*2^(n+1)≤k+20366 := by
  have h:=recursive_exact n
  exact ⟨⟨cost (n+1),h.forward,cost_closed n⟩,fun k w=>by have hl:=h.lowerForward k w; have hc:=cost_closed n; omega⟩

end HyperbolicBugma.RecursivePhysical
