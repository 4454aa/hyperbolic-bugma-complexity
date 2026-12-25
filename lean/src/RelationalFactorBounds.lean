import RelationalBounds
namespace HyperbolicBugma.Segments

/-- The abstract wire lengths choose one compass pose. Alternative
orientations may shorten an edge, so lower projection uses a bounded
factor L, not an unjustified exact inequality. -/
theorem project_visits_rel_factor {S A : Type} {step : S→S→Prop} {cut : S→Prop}
    {edge : A→A→Nat→Prop} {rel : S→A→Prop} (L : Nat)
    (localProjection : ∀ {s t k a},First step cut s t k→rel s a→
      ∃ b m,rel t b ∧ WPath edge a b m ∧ m≤L*k)
    {s t : S} {k : Nat} (visits : Visits step cut s t k) {a : A} (ha : rel s a) :
    ∃ b m,rel t b ∧ WPath edge a b m ∧ m≤L*k := by
  induction visits generalizing a with
  | nil=>exact ⟨a,0,ha,WPath.nil _,by simp⟩
  | cons h _ ih=>
    obtain ⟨b,j,hb,hp,hj⟩:=localProjection h ha
    obtain ⟨c,m,hc,hq,hm⟩:=ih hb
    refine ⟨c,j+m,hc,wpath_append hp hq,?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add hj hm

theorem physical_bounds_rel_factor {S A : Type} {step : S→S→Prop} {cut : S→Prop}
    {edge : A→A→Nat→Prop} {rel clean : S→A→Prop} {goal : S→Prop} (C L : Nat)
    (localProjection : ∀ {s t k a},First step cut s t k→rel s a→
      ∃ b m,rel t b ∧ WPath edge a b m ∧ m≤L*k)
    (localLift : ∀ {s a b m},clean s a→edge a b m→
      ∃ t k,clean t b ∧ Path step s t k ∧ k≤C*m)
    {s : S} {a b : A} {m : Nat} (hs : rel s a) (hs' : clean s a)
    (endCut : ∀ t,goal t→cut t)
    (endProject : ∀ t b',goal t→rel t b'→b'=b)
    (endLift : ∀ t,clean t b→goal t)
    (w : WPath edge a b m) (lower : ∀ k,WPath edge a b k→m≤k) :
    (∃ t k,goal t ∧ Path step s t k ∧ k≤C*m) ∧
    ∀ t k,goal t→Path step s t k→m≤L*k := by
  constructor
  · obtain ⟨t,k,hc,hp,hk⟩:=lift_rel_bounded (edge:=edge) (clean:=clean) (step:=step) (C:=C)
      (fun h e=>localLift h e) w hs'
    exact ⟨t,k,endLift t hc,hp,hk⟩
  · intro t k hg hp
    obtain ⟨b',j,hrel,hw,hj⟩:=project_visits_rel_factor (edge:=edge) (rel:=rel) (step:=step) L
      (fun f h=>localProjection f h) (factor_at_cuts hp (endCut t hg)) hs
    rw [endProject t b' hg hrel] at hw
    exact Nat.le_trans (lower j hw) hj

end HyperbolicBugma.Segments

namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.Segments

theorem physical_timer_bounds_rel_factor {S : Type} (n C L : Nat)
    {step : S→S→Prop} {cut : S→Prop} {rel clean : S→Completed (n+1)→Prop} {goal : S→Prop}
    (localProjection : ∀ {s t k a},First step cut s t k→rel s a→
      ∃ b m,rel t b ∧ WPath (CompletedEdge (n+1)) a b m ∧ m≤L*k)
    (localLift : ∀ {s a b m},clean s a→CompletedEdge (n+1) a b m→
      ∃ t k,clean t b ∧ Path step s t k ∧ k≤C*m)
    {s : S} (hs : rel s (.live (left (n+1)))) (hs' : clean s (.live (left (n+1))))
    (endCut : ∀ t,goal t→cut t)
    (endProject : ∀ t b,goal t→rel t b→b=.win)
    (endLift : ∀ t,clean t .win→goal t) :
    (∃ t k,goal t ∧ Path step s t k ∧ k≤C*(11894*2^(n+1)-20356)) ∧
      ∀ t k,goal t→Path step s t k→11894*2^(n+1)-20356≤L*k := by
  have h:=completed_optimum n
  rw [completed_cost] at h
  exact physical_bounds_rel_factor C L localProjection localLift hs hs' endCut endProject endLift h.1 h.2

theorem factor_three_exp {n k : Nat} (hn : 3≤n)
    (h : 11894*2^n-20356≤3*k) : 3000*2^n≤k := by
  have hp:=(timer_cost_exp hn).1
  omega
end HyperbolicBugma.RecursivePhysical
