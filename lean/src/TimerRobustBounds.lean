import TimerEndToEnd
namespace HyperbolicBugma.Segments

theorem lift_clean_bounded {S A : Type} {step : S→S→Prop}
    {edge : A→A→Nat→Prop} (f : S→A) (clean : S→Prop) (C : Nat)
    (localLift : ∀ {s b c},clean s→edge (f s) b c→
      ∃ t k,clean t ∧ f t=b ∧ Path step s t k ∧ k≤C*c)
    {s : S} {a b : A} {n : Nat} (p : WPath edge a b n)
    (hs : clean s) (ha : f s=a) :
    ∃ t k,clean t ∧ f t=b ∧ Path step s t k ∧ k≤C*n := by
  induction p generalizing s with
  | nil=>exact ⟨s,0,hs,ha,.nil _,by simp⟩
  | cons h _ ih=>
    rw [←ha] at h
    obtain ⟨u,k,hu,hfu,hpath,hk⟩:=localLift hs h
    obtain ⟨t,m,ht,hft,hpath',hm⟩:=ih hu hfu
    refine ⟨t,k+m,ht,hft,path_append hpath hpath',?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add hk hm

/-- A sound relaxation may introduce false short edges. Only the
projection to that relaxation and bounded realizable clean witnesses
are needed for an exponential lower/upper sandwich. -/
theorem physical_bounds {S A : Type} {step : S→S→Prop} {cut : S→Prop}
    {edge : A→A→Nat→Prop} (f : S→A) (clean goal : S→Prop) (C : Nat)
    (localProjection : ∀ {s t n},First step cut s t n→
      ∃ c,WPath edge (f s) (f t) c ∧ c≤n)
    (localLift : ∀ {s b c},clean s→edge (f s) b c→
      ∃ t k,clean t ∧ f t=b ∧ Path step s t k ∧ k≤C*c)
    {s : S} {b : A} {n : Nat} (hs : clean s)
    (endProject : ∀ t,goal t→cut t ∧ f t=b)
    (endLift : ∀ t,clean t→f t=b→goal t)
    (w : WPath edge (f s) b n)
    (lower : ∀ k,WPath edge (f s) b k→n≤k) :
    (∃ t k,goal t ∧ Path step s t k ∧ k≤C*n) ∧
      ∀ t k,goal t→Path step s t k→n≤k := by
  constructor
  · obtain ⟨t,k,hc,hf,hp,hk⟩:=lift_clean_bounded f clean C localLift w hs rfl
    exact ⟨t,k,endLift t hc hf,hp,hk⟩
  · intro t k hg hp
    obtain ⟨ht,hf⟩:=endProject t hg
    obtain ⟨m,hm,hmk⟩:=project_visits f localProjection (factor_at_cuts hp ht)
    rw [hf] at hm
    exact Nat.le_trans (lower m hm) hmk

end HyperbolicBugma.Segments

namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

/-- It is not necessary to assert that every relaxed fast graph edge is
realizable at exactly its relaxed cost. For exponential shortest paths,
bounded-factor actual lifts suffice. -/
theorem physical_timer_bounds_of_interfaces {S : Type} (n C : Nat)
    {step : S→S→Prop} {cut : S→Prop} (f : S→Completed (n+1))
    (clean goal : S→Prop)
    (localProjection : ∀ {s t l},First step cut s t l→
      ∃ c,WPath (CompletedEdge (n+1)) (f s) (f t) c ∧ c≤l)
    (localLift : ∀ {s b c},clean s→CompletedEdge (n+1) (f s) b c→
      ∃ t k,clean t ∧ f t=b ∧ Path step s t k ∧ k≤C*c)
    {s : S} (hs : clean s) (hstart : f s=.live (left (n+1)))
    (endProject : ∀ t,goal t→cut t ∧ f t=.win)
    (endLift : ∀ t,clean t→f t=.win→goal t) :
    (∃ t k,goal t ∧ Path step s t k ∧ k≤C*(11894*2^(n+1)-20356)) ∧
    ∀ t k,goal t→Path step s t k→11894*2^(n+1)-20356≤k := by
  have h:=completed_optimum n
  rw [completed_cost,←hstart] at h
  exact physical_bounds f clean goal C localProjection localLift hs endProject endLift h.1 h.2

theorem timer_cost_exp {n : Nat} (hn : 3≤n) :
    9000*2^n≤11894*2^n-20356 ∧ 11894*2^n-20356≤11894*2^n := by
  have h8 : 8≤2^n := by
    have h : 2^3≤2^n := Nat.pow_le_pow_right (by decide : 0<2) hn
    exact h
  omega

end HyperbolicBugma.RecursivePhysical
