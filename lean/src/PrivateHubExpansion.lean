import GadgetSource
namespace HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.RouteContraction

/-- A private hub has four separate sockets.  Socket 0 faces its device,
1 its matching edge, 2 the optional start, 3 the optional goal.
Unused sockets can remain blind ends.  Start and target are distinct
single-port devices, even when the corresponding source port is the same. -/
inductive Socket where
  | device (p : Port)
  | hub (p : Port) (side : Fin 4)
  | start
  | goal
  deriving DecidableEq, Repr

def Socket.valid (S : Instance) : Socket→Prop
  | .device p=>validPort S p
  | .hub p _=>validPort S p
  | .start=>validPort S S.start
  | .goal=>validPort S S.goal

def collapse (S : Instance) : Socket→Port
  | .device p=>p
  | .hub p _=>p
  | .start=>S.start
  | .goal=>S.goal

/-- Precisely the matching edges to be routed in the strip; the two
directions of each physical edge are represented separately.  Hub and
device-internal transitions do not appear here. -/
inductive Connector (S : Instance) : Socket→Socket→Prop where
  | spokeOut (p : Port) : validPort S p→Connector S (.device p) (.hub p 0)
  | spokeIn (p : Port) : validPort S p→Connector S (.hub p 0) (.device p)
  | mate (p q : Port) : matched S p q→Connector S (.hub p 1) (.hub q 1)
  | startOut : Connector S .start (.hub S.start 2)
  | startIn : Connector S (.hub S.start 2) .start
  | goalOut : Connector S .goal (.hub S.goal 3)
  | goalIn : Connector S (.hub S.goal 3) .goal

theorem connector_symm {S : Instance} {a b : Socket} (h : Connector S a b) : Connector S b a := by
  cases h with
  | spokeOut p h=>exact .spokeIn p h
  | spokeIn p h=>exact .spokeOut p h
  | mate p q h=>exact .mate q p (matched_symm h)
  | startOut=>exact .startIn
  | startIn=>exact .startOut
  | goalOut=>exact .goalIn
  | goalIn=>exact .goalOut

theorem connector_valid {S : Instance} (hS : Valid S) {a b : Socket} (h : Connector S a b) :
    a.valid S ∧ b.valid S := by
  cases h with
  | spokeOut p hp=>exact ⟨hp,hp⟩
  | spokeIn p hp=>exact ⟨hp,hp⟩
  | mate p q hm=>exact ⟨(hS.matching_valid hm).1,(hS.matching_valid hm).2.1⟩
  | startOut=>exact ⟨hS.start,hS.start⟩
  | startIn=>exact ⟨hS.start,hS.start⟩
  | goalOut=>exact ⟨hS.goal,hS.goal⟩
  | goalIn=>exact ⟨hS.goal,hS.goal⟩

/-- Every expanded physical socket is matched to at most one external
socket. In particular a source port that is both start and goal does
not create a degree-five hub or duplicate any physical socket. -/
private theorem hubConnector_view {S : Instance} {p : Port} {u : Fin 4} {b : Socket}
    (h : Connector S (.hub p u) b) :
    (u=0∧b=.device p)∨
    (u=1∧∃ q,b=.hub q 1∧matched S p q)∨
    (u=2∧p=S.start∧b=.start)∨
    (u=3∧p=S.goal∧b=.goal) := by
  cases h with
  | spokeIn p hp=>exact Or.inl ⟨rfl,rfl⟩
  | mate p q hm=>exact Or.inr (Or.inl ⟨rfl,q,rfl,hm⟩)
  | startIn=>exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  | goalIn=>exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))

theorem connector_unique {S : Instance} (hS : Valid S) {a b c : Socket}
    (h : Connector S a b) (h' : Connector S a c) : b=c := by
  cases a with
  | device p=>cases h; cases h'; rfl
  | start=>cases h; cases h';rfl
  | goal=>cases h; cases h';rfl
  | hub p u=>
    rcases hubConnector_view h with ⟨hu,rfl⟩|⟨hu,q,rfl,hm⟩|⟨hu,hp,rfl⟩|⟨hu,hp,rfl⟩ <;>
      rcases hubConnector_view h' with ⟨hu',rfl⟩|⟨hu',r,rfl,hm'⟩|⟨hu',hp',rfl⟩|⟨hu',hp',rfl⟩
    all_goals first
      | rfl
      | have h₁ := congrArg Fin.val hu
        have h₂ := congrArg Fin.val hu'
        simp at h₁ h₂
        omega
      | exact congrArg (fun p=>Socket.hub p 1) (hS.matching_unique hm hm')

theorem connector_ne {S : Instance} (hS : Valid S) {a b : Socket} (h : Connector S a b) : a≠b := by
  cases h with
  | spokeOut=>intro he; contradiction
  | spokeIn=>intro he; contradiction
  | mate p q hm=>
    intro he
    have hpq : p=q := by simpa using he
    exact (hS.matching_valid hm).2.2 hpq
  | startOut=>intro he; contradiction
  | startIn=>intro he; contradiction
  | goalOut=>intro he; contradiction
  | goalIn=>intro he; contradiction

structure ExpandedState where
  pos : Socket
  labels : Nat→Nat×Nat
def project (S : Instance) (a : ExpandedState) : LogicalState := ⟨collapse S a.pos,a.labels⟩
def atHub (a : LogicalState) : ExpandedState := ⟨.hub a.pos 0,a.labels⟩
def initialExpanded (S : Instance) : ExpandedState := ⟨.start,getLabel S⟩

inductive Step (S : Instance) : ExpandedState→ExpandedState→Prop where
  | wire (a b : Socket) (bs : Nat→Nat×Nat) : Connector S a b→Step S ⟨a,bs⟩ ⟨b,bs⟩
  | hub (p : Port) (u v : Fin 4) (bs : Nat→Nat×Nat) : validPort S p→Step S ⟨.hub p u,bs⟩ ⟨.hub p v,bs⟩
  | branch (p q : Port) (bs : Nat→Nat×Nat) : branchEdge S p q→Step S ⟨.device p,bs⟩ ⟨.device q,bs⟩
  | lock (p : Port) (bs : Nat→Nat×Nat) : isLock S p.block→allowed (bs p.block) p.side.val→
      Step S ⟨.device p,bs⟩ ⟨.device ⟨p.block,opposite p.side⟩,update bs p.block (flip (bs p.block) p.side.val)⟩

theorem project_connector {S : Instance} {a b : Socket} (h : Connector S a b)
    (bs : Nat→Nat×Nat) :
    Reach (sourceStep S) (project S ⟨a,bs⟩) (project S ⟨b,bs⟩) := by
  cases h with
  | mate p q hm=>exact Reach.snoc (Reach.refl _) (Ideal.travel p q bs (Or.inl hm))
  | spokeOut=>exact Reach.refl _
  | spokeIn=>exact Reach.refl _
  | startOut=>exact Reach.refl _
  | startIn=>exact Reach.refl _
  | goalOut=>exact Reach.refl _
  | goalIn=>exact Reach.refl _

theorem project_step {S : Instance} {a b : ExpandedState} (h : Step S a b) :
    Reach (sourceStep S) (project S a) (project S b) := by
  cases h with
  | wire a b bs hw=>exact project_connector hw bs
  | hub p u v bs hp=>exact Reach.refl _
  | branch p q bs hb=>exact Reach.snoc (Reach.refl _) (Ideal.travel p q bs (Or.inr hb))
  | lock p bs hl ha=>exact Reach.snoc (Reach.refl _) (Ideal.cross p bs hl ha)

theorem project_reach {S : Instance} {a b : ExpandedState} (r : Reach (Step S) a b) :
    Reach (sourceStep S) (project S a) (project S b) := by
  induction r with
  | refl=>exact Reach.refl _
  | snoc _ hs ih=>exact reach_trans ih (project_step hs)

theorem lift_step {S : Instance} (hS : Valid S) {a b : LogicalState}
    (h : sourceStep S a b) : Reach (Step S) (atHub a) (atHub b) := by
  cases h with
  | travel p q bs hw=>
    rcases hw with hm|hb
    · obtain ⟨hp,hq,_⟩:=hS.matching_valid hm
      exact Reach.snoc (Reach.snoc
        (Reach.snoc (Reach.refl _) (Step.hub p 0 1 bs hp))
        (Step.wire _ _ bs (Connector.mate p q hm)))
        (Step.hub q 1 0 bs hq)
    · obtain ⟨hp,hq⟩:=branch_valid hb
      exact Reach.snoc (Reach.snoc
        (Reach.snoc (Reach.refl _) (Step.wire _ _ bs (Connector.spokeIn p hp)))
        (Step.branch p q bs hb))
        (Step.wire _ _ bs (Connector.spokeOut q hq))
  | cross p bs hl ha=>
    have hp : validPort S p := Or.inl hl
    let q : Port:=⟨p.block,opposite p.side⟩
    have hq : validPort S q := Or.inl hl
    exact Reach.snoc (Reach.snoc
      (Reach.snoc (Reach.refl _) (Step.wire _ _ bs (Connector.spokeIn p hp)))
      (Step.lock p bs hl ha))
      (Step.wire _ _ _ (Connector.spokeOut q hq))

theorem lift_reach {S : Instance} (hS : Valid S) {a b : LogicalState}
    (r : Reach (sourceStep S) a b) : Reach (Step S) (atHub a) (atHub b) := by
  induction r with
  | refl=>exact Reach.refl _
  | snoc _ hs ih=>exact reach_trans ih (lift_step hS hs)

def expansionSolvable (S : Instance) : Prop :=
  ∃ t, t.pos=.goal ∧ Reach (Step S) (initialExpanded S) t

/-- Expanding by private four-socket hubs and separate initial/target
spurs preserves all reachable source labels and goal reachability. -/
theorem expansion_iff {S : Instance} (hS : Valid S) :
    expansionSolvable S ↔ solvable S := by
  constructor
  · rintro ⟨t,ht,hr⟩
    refine ⟨project S t,?_,project_reach hr⟩
    simp [project,ht,collapse]
  · rintro ⟨t,ht,hr⟩
    have hstart : Reach (Step S) (initialExpanded S) (atHub (initial S)) :=
      Reach.snoc (Reach.snoc (Reach.refl _) (Step.wire _ _ _ Connector.startOut))
        (Step.hub S.start 2 0 _ hS.start)
    have hmid := reach_trans hstart (lift_reach hS hr)
    have hgoal : Reach (Step S) (atHub t) ⟨.goal,t.labels⟩ := by
      unfold atHub
      rw [ht]
      exact Reach.snoc (Reach.snoc (Reach.refl _) (Step.hub S.goal 0 3 _ hS.goal))
        (Step.wire _ _ _ Connector.goalIn)
    exact ⟨⟨.goal,t.labels⟩,rfl,reach_trans hmid hgoal⟩

end HyperbolicBugma.PrivateHubExpansion
