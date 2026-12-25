import RecursiveOptimum
import PeriodicMap
import Segments

namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

inductive Completed (n : Nat) where
  | live : State n→Completed n
  | win : Completed n
  deriving DecidableEq,Repr

inductive CompletedEdge (n : Nat) : Completed n→Completed n→Nat→Prop where
  | regular {a b : State n} {k : Nat} : Edge a b k → CompletedEdge n (.live a) (.live b) k
  | attack : CompletedEdge n (.live (right n)) .win 10

theorem complete_regular_path {n : Nat} {s t : State n} {k : Nat}
    (w : WPath (@Edge n) s t k) : WPath (CompletedEdge n) (.live s) (.live t) k := by
  induction w with
  | nil => exact WPath.nil _
  | cons h _ ih => exact WPath.cons (CompletedEdge.regular h) ih

theorem win_no_exit {n : Nat} {b : Completed n} {k : Nat} : ¬CompletedEdge n .win b k := by
  intro h; cases h

theorem win_terminal {n : Nat} {b : Completed n} {k : Nat} (w : WPath (CompletedEdge n) .win b k) :
    b=.win ∧ k=0 := by
  cases w with
  | nil=>exact ⟨rfl,rfl⟩
  | cons h _ => exact False.elim (win_no_exit h)

theorem win_path_decomp {n : Nat} {a b : Completed n} {k : Nat}
    (w : WPath (CompletedEdge n) a b k) :
    b=.win → ∀ s, a=.live s → ∃ j, WPath (@Edge n) s (right n) j ∧ k=j+10 := by
  induction w with
  | nil => intro hb s ha; rw [hb] at ha; contradiction
  | @cons a u b m l h w ih =>
    intro hb s ha
    cases h with
    | regular h =>
      cases ha
      obtain ⟨j,hj,hjl⟩ := ih hb _ rfl
      exact ⟨m+j,WPath.cons h hj,by omega⟩
    | attack =>
      have hh := win_terminal w
      cases ha
      exact ⟨0,WPath.nil _,by omega⟩

theorem completed_optimum (n : Nat) :
    WPath (CompletedEdge (n+1)) (.live (left (n+1))) .win (cost (n+1)+10) ∧
    ∀ k, WPath (CompletedEdge (n+1)) (.live (left (n+1))) .win k→cost (n+1)+10≤k := by
  have ex:=recursive_exact n
  constructor
  · exact wpath_append (complete_regular_path ex.forward) (by simpa using WPath.cons CompletedEdge.attack (WPath.nil _))
  · intro k w
    obtain ⟨j,hj,hk⟩ := win_path_decomp w rfl _ rfl
    have hl:=ex.lowerForward j hj
    omega

theorem completed_cost (n : Nat) : cost (n+1)+10=11894*2^(n+1)-20356 := by
  have h:=cost_closed n
  omega

/-- Complete reduction theorem: no assumption is made about the length or
optimality of any concrete successful path. The only remaining proof
obligations are first-return projection and clean lifting for the actual
board geometry. The final numerical formula follows without additional
search, for every depth. -/
theorem physical_timer_optimum_of_interfaces {S : Type} (n : Nat)
    {step : S→S→Prop} {cut : S→Prop} (f : S→Completed (n+1))
    (clean goal : S→Prop)
    (localProjection : ∀ {s t l}, First step cut s t l →
      ∃ c, WPath (CompletedEdge (n+1)) (f s) (f t) c ∧ c≤l)
    (localLift : ∀ {s b c}, clean s → CompletedEdge (n+1) (f s) b c →
      ∃ t, clean t ∧ f t=b ∧ Path step s t c)
    {s : S} (hs : clean s) (hstart : f s=.live (left (n+1)))
    (endProject : ∀ t,goal t→cut t ∧ f t=.win)
    (endLift : ∀ t,clean t→f t=.win→goal t) :
    (∃ t, goal t ∧ Path step s t (11894*2^(n+1)-20356)) ∧
    ∀ t k, goal t→Path step s t k→11894*2^(n+1)-20356≤k := by
  have h:=completed_optimum n
  rw [← completed_cost]
  rw [← hstart] at h
  exact physical_optimum f clean goal localProjection localLift hs endProject endLift h.1 h.2

/-- The address count of the concrete infinite family and its exact
regular-cut optimum are both unconditional. The physical interpretation
of every first-return segment is kept explicit in the preceding theorem. -/
theorem map_and_cut_optimum (n : Nat) (hn : 3≤n+1) :
    (HyperbolicBugma.Periodic.periodicMap (n+1)).Nodup ∧
    (HyperbolicBugma.Periodic.periodicMap (n+1)).length=18171*(n+1)-12160 ∧
    WPath (CompletedEdge (n+1)) (.live (left (n+1))) .win (11894*2^(n+1)-20356) ∧
    ∀ k, WPath (CompletedEdge (n+1)) (.live (left (n+1))) .win k→11894*2^(n+1)-20356≤k := by
  obtain ⟨h1,h2⟩ := HyperbolicBugma.Periodic.actual_periodic_cell_count hn
  have h:=completed_optimum n
  rw [completed_cost] at h
  exact ⟨h1,h2,h.1,h.2⟩

end HyperbolicBugma.RecursivePhysical
