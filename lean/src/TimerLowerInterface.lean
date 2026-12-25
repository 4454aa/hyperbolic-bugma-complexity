import ActualFirstLock
import WireProjectionAll
import RelationalFactorBounds
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
open HyperbolicBugma.Physical HyperbolicBugma.FastDistances
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def reachableAbstract {n : Nat} (a : RecursivePhysical.State n) : Prop :=
  ∃ j,WPath (@RecursivePhysical.Edge n) (left n) a j

def TimerRelation (n : Nat) (s : Game.State) : Completed n→Prop
  | .live a=>∃ d : TimerCutData n,s=d.phys ∧ a=d.abs ∧ reachableAbstract a
  | .win=>s.status=1

theorem reachable_extend {n : Nat} {a b : RecursivePhysical.State n} {m : Nat}
    (ha : reachableAbstract a) (h : WPath (@RecursivePhysical.Edge n) a b m) : reachableAbstract b := by
  obtain ⟨j,hj⟩:=ha
  exact ⟨j+m,wpath_append hj h⟩

theorem right_from_reachable {n : Nat} (hn : 0<n) {d : TimerCutData n}
    (hr : reachableAbstract d.abs) (hp : d.abs.port=5) : d.abs=right n := by
  cases n with
  | zero=>omega
  | succ n =>
    obtain ⟨j,h⟩:=hr
    exact ((recursive_exact n).uniqueEndpoint _ _ _ (Or.inl rfl) h).2 hp

def TimerCutData.networkRoot {n : Nat} (d : TimerCutData n) : Nat :=
  2*(8*d.l+4*d.b+d.j)+(if d.rev then 1 else 0)

/-- Only the outer transport semantic interface remains: at a cut exit,
a true visit reaches a canonical board without changing stock labels,
or wins; its pose trace lies in the relaxed transport graph. -/
def OuterTransportSound (n : Nat) (U : Network) : Prop :=
  ∀ (d : TimerCutData n) (t : Game.State) (k : Nat),
    outerVisit (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) t k →
    (∃ D : TimerCutData n,t=D.phys ∧ stockLabels n D.get=stockLabels n d.get ∧
      FastDistances.Walk (next U d.networkRoot) (special U) U.ports[D.networkRoot]! k) ∨
    (t.status=1 ∧ FastDistances.Walk (next U d.networkRoot) (special U) (win U) k)

theorem timer_relation_first {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (houter : OuterTransportSound n U) {s t : Game.State} {k : Nat} {a : Completed n}
    (P : First (usefulAction (timerInitialGeometry n)) (globalCut n) s t k)
    (ha : TimerRelation n s a) :
    ∃ b m,TimerRelation n t b ∧ WPath (CompletedEdge n) a b m ∧ m≤3*k := by
  cases a with
  | win=>
    have hs:s.status=1:=ha
    cases P with
    | hit h _=>have hh:=actual_source_live h.1;omega
    | extend h _ _=>have hh:=actual_source_live h.1;omega
  | live a=>
    obtain ⟨d,rfl,rfl,hreach⟩:=ha
    rcases d.first_project_or_outer hn P with h|h
    · obtain ⟨D,rfl,m,hw,hm⟩:=h
      exact ⟨.live D.abs,m,⟨D,rfl,rfl,reachable_extend hreach hw⟩,complete_regular_path hw,by omega⟩
    · rcases houter d t k h with h|h
      · obtain ⟨D,rfl,hlabel,hw⟩:=h
        have hd₁:4*d.b+d.j<8:=by have:=d.hb;have:=d.hj;omega
        have hd₂:4*D.b+D.j<8:=by have:=D.hb;have:=D.hj;omega
        have hr₁:(if d.rev then 1 else 0)<2:=by cases d.rev <;> decide
        have hr₂:(if D.rev then 1 else 0)<2:=by cases D.rev <;> decide
        have hw' : FastDistances.Walk (next U (2*(8*d.l+(4*d.b+d.j))+(if d.rev then 1 else 0)))
          (special U) U.ports[2*(8*D.l+(4*D.b+D.j))+(if D.rev then 1 else 0)]! k := by
          simpa [TimerCutData.networkRoot,Nat.add_assoc] using hw
        obtain ⟨m,hp,hm⟩:=relaxed_port_project hT hU hcheck hsingle hn d.hl hd₁ hr₁ D.hl hd₂ hr₂ hw' d.get
        have hpath : WPath (@RecursivePhysical.Edge n) d.abs D.abs m := by
          simpa [TimerCutData.abs,logicalBoard,portLabel,hlabel,Nat.add_assoc] using hp
        exact ⟨.live D.abs,m,⟨D,rfl,rfl,reachable_extend hreach hpath⟩,complete_regular_path hpath,hm⟩
      · obtain ⟨hwin,hw⟩:=h
        have hd₁:4*d.b+d.j<8:=by have:=d.hb;have:=d.hj;omega
        have hr₁:(if d.rev then 1 else 0)<2:=by cases d.rev <;> decide
        have hw' : FastDistances.Walk (next U (2*(8*d.l+(4*d.b+d.j))+(if d.rev then 1 else 0)))
          (special U) (win U) k := by simpa [TimerCutData.networkRoot,Nat.add_assoc] using hw
        obtain ⟨hl,hk,hcost⟩:=relaxed_win_port hT hU hcheck hsingle hn d.hl hd₁ hr₁ hw'
        have hp : d.abs.port=5 := by simp [TimerCutData.abs,logicalBoard,portLabel,hl];omega
        have he:=right_from_reachable (by omega : 0<n) hreach hp
        refine ⟨.win,10,hwin,?_,hcost⟩
        rw [he]
        simpa using WPath.cons (CompletedEdge.attack (n:=n)) (WPath.nil _)

theorem timer_lower {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (houter : OuterTransportSound n U)
    {s t : Game.State} (hs : TimerRelation n s (.live (left n))) (ht : t.status=1)
    {k : Nat} (P : Segments.Path (actualAction (timerInitialGeometry n)) s t k) :
    3000*2^n≤k := by
  have w:=successful_useful P ht
  have v:=factor_at_cuts w (show globalCut n t from Or.inr ht)
  obtain ⟨b,m,hb,hp,hm⟩:=project_visits_rel_factor (edge:=CompletedEdge n) (rel:=TimerRelation n) 3
    (fun f h=>timer_relation_first hn hT hU hcheck hsingle houter f h) v hs
  have he:b=.win:=by
    cases b with
    | win=>rfl
    | live a=>
      obtain ⟨D,hD,_,_⟩:=hb
      rw [hD] at ht
      have hz:D.phys.status=0:=timerBoard_status _ _ _ _ _
      omega
  rw [he] at hp
  cases n with
  | zero=>omega
  | succ n=>
    have H:11894*2^(n+1)-20356≤m:=by
      rw [←completed_cost n]
      exact (completed_optimum n).2 m hp
    exact factor_three_exp hn (Nat.le_trans H hm)

end HyperbolicBugma.GlobalTransport
