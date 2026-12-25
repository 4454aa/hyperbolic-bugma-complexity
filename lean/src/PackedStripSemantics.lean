import PackedWireList
namespace HyperbolicBugma.PackedStripSemantics
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes
open HyperbolicBugma.RouteContraction

/-- Only intra-device actions, not connector transport. These are the
hub, true three-way branch and exact two-tunnel locking operations. -/
inductive LocalStep (S : Instance) : ExpandedState→ExpandedState→Prop where
  | hub (p : Port) (u v : Fin 4) (bs : Nat→Nat×Nat) : validPort S p→
    LocalStep S ⟨.hub p u,bs⟩ ⟨.hub p v,bs⟩
  | branch (p q : Port) (bs : Nat→Nat×Nat) : branchEdge S p q→
    LocalStep S ⟨.device p,bs⟩ ⟨.device q,bs⟩
  | lock (p : Port) (bs : Nat→Nat×Nat) : isLock S p.block→allowed (bs p.block) p.side.val→
    LocalStep S ⟨.device p,bs⟩ ⟨.device ⟨p.block,opposite p.side⟩,update bs p.block (flip (bs p.block) p.side.val)⟩

theorem LocalStep.step {S : Instance} {a b : ExpandedState} (h : LocalStep S a b) : Step S a b := by
  cases h with
  | hub p u v bs hp=>exact Step.hub p u v bs hp
  | branch p q bs hb=>exact Step.branch p q bs hb
  | lock p bs hl ha=>exact Step.lock p bs hl ha

theorem LocalStep.valid {S : Instance} {a b : ExpandedState} (h : LocalStep S a b) :
    a.pos.valid S ∧ b.pos.valid S := by
  cases h with
  | hub p u v bs hp=>exact ⟨hp,hp⟩
  | branch p q bs hb=>exact branch_valid hb
  | lock p bs hl ha=>exact ⟨Or.inl hl,Or.inl hl⟩

theorem Step.valid {S : Instance} (hS : Valid S) {a b : ExpandedState} (h : Step S a b) :
    a.pos.valid S ∧ b.pos.valid S := by
  cases h with
  | wire a b bs hw=>exact connector_valid hS hw
  | hub p u v bs hp=>exact ⟨hp,hp⟩
  | branch p q bs hb=>exact branch_valid hb
  | lock p bs hl ha=>exact ⟨Or.inl hl,Or.inl hl⟩

abbrev PackedState := Port×(Nat→Nat×Nat)

def pack {S : Instance} {w : Nat} (B : Bandwidth S w) (a : ExpandedState) : PackedState :=
  (socketPort B a.pos,a.labels)

theorem pack_injective {S : Instance} {w : Nat} (B : Bandwidth S w)
    {a b : ExpandedState} (ha : a.pos.valid S) (hb : b.pos.valid S)
    (he : pack B a=pack B b) : a=b := by
  have h₁:=socketPort_injective B ha hb (congrArg Prod.fst he)
  have h₂:=congrArg Prod.snd he
  cases a; cases b; simp_all [pack]

def deviceRel {S : Instance} {w : Nat} (B : Bandwidth S w) (a b : PackedState) : Prop :=
  ∃ u v,LocalStep S u v∧pack B u=a∧pack B v=b

def PackedIdeal {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    PackedState→PackedState→Prop := IdealStep (actualSubdivision hS B) (deviceRel B)
def PackedActual {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    (Node×(Nat→Nat×Nat))→(Node×(Nat→Nat×Nat))→Prop :=
  ActualStep (actualSubdivision hS B) (deviceRel B)

theorem lift_connector {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) (bs : Nat→Nat×Nat) :
    PackedIdeal hS B (pack B ⟨a,bs⟩) (pack B ⟨b,bs⟩) := by
  let i : PackedWire B := ⟨connectorWire hS B h,connectorWire_witness hS B h⟩
  rcases connectorWire_endpoints hS B h with ⟨hl,hh⟩|⟨hl,hh⟩
  · have h' : PackedIdeal hS B (i.val.lo,bs) (i.val.hi,bs) :=
      IdealStep.forward (r:=actualSubdivision hS B) (device:=deviceRel B) i bs
    change PackedIdeal hS B (socketPort B a,bs) (socketPort B b,bs)
    change PackedIdeal hS B ((connectorWire hS B h).lo,bs) ((connectorWire hS B h).hi,bs) at h'
    rwa [hl,hh] at h'
  · have h' : PackedIdeal hS B (i.val.hi,bs) (i.val.lo,bs) :=
      IdealStep.backward (r:=actualSubdivision hS B) (device:=deviceRel B) i bs
    change PackedIdeal hS B (socketPort B a,bs) (socketPort B b,bs)
    change PackedIdeal hS B ((connectorWire hS B h).hi,bs) ((connectorWire hS B h).lo,bs) at h'
    rwa [hl,hh] at h'

theorem lift_local {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (h : LocalStep S a b) :
    PackedIdeal hS B (pack B a) (pack B b) :=
  IdealStep.device ⟨a,b,h,rfl,rfl⟩

theorem lift_step {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (h : Step S a b) :
    PackedIdeal hS B (pack B a) (pack B b) := by
  cases h with
  | wire a b bs hw=>exact lift_connector hS B hw bs
  | hub p u v bs hp=>exact lift_local hS B (LocalStep.hub p u v bs hp)
  | branch p q bs hb=>exact lift_local hS B (LocalStep.branch p q bs hb)
  | lock p bs hl ha=>exact lift_local hS B (LocalStep.lock p bs hl ha)

theorem lift_expanded {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (r : Reach (Step S) a b) :
    Reach (PackedIdeal hS B) (pack B a) (pack B b) :=
  reach_map (pack B) (fun h=>lift_step hS B h) r

/-- Any packed ideal move made from a valid encoded socket is exactly a
source-expanded move; no spurious coordinate locations can become states
of the logical gadget network. -/
theorem packed_step_reflect {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {x y : PackedState} (h : PackedIdeal hS B x y)
    {a : ExpandedState} (ha : a.pos.valid S) (he : pack B a=x) :
    ∃ b,b.pos.valid S∧Step S a b∧pack B b=y := by
  cases h with
  | device hd=>
    obtain ⟨u,v,hl,hu,hv⟩:=hd
    obtain ⟨hvalid,hvalid'⟩:=hl.valid
    have hEq:=pack_injective B ha hvalid (he.trans hu.symm)
    subst u
    exact ⟨v,hvalid',hl.step,hv⟩
  | forward i bs=>
    obtain ⟨u,v,hc,hl,hh⟩:=i.property
    obtain ⟨hu,hv⟩:=connector_valid hS hc
    have he' : pack B ⟨u,bs⟩ = (i.val.lo,bs) := by unfold pack; rw [←hl]
    have hEq := pack_injective B ha hu (he.trans he'.symm)
    subst a
    exact ⟨⟨v,bs⟩,hv,Step.wire u v bs hc,by unfold pack; rw [←hh];rfl⟩
  | backward i bs=>
    obtain ⟨u,v,hc,hl,hh⟩:=i.property
    obtain ⟨hu,hv⟩:=connector_valid hS hc
    have he' : pack B ⟨v,bs⟩ = (i.val.hi,bs) := by unfold pack; rw [←hh]
    have hEq := pack_injective B ha hv (he.trans he'.symm)
    subst a
    exact ⟨⟨u,bs⟩,hu,Step.wire v u bs (connector_symm hc),by unfold pack; rw [←hl];rfl⟩

theorem packed_reach_reflect {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {x y : PackedState} (r : Reach (PackedIdeal hS B) x y)
    {a : ExpandedState} (ha : a.pos.valid S) (he : pack B a=x) :
    ∃ b,b.pos.valid S∧Reach (Step S) a b∧pack B b=y := by
  induction r with
  | refl=>exact ⟨a,ha,Reach.refl _,he⟩
  | snoc _ hs ih=>
    obtain ⟨c,hc,hr,hec⟩:=ih
    obtain ⟨b,hb,hcb,heb⟩:=packed_step_reflect hS B hs hc hec
    exact ⟨b,hb,Reach.snoc hr hcb,heb⟩

theorem packed_reach_iff {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (ha : a.pos.valid S) (hb : b.pos.valid S) :
    Reach (PackedIdeal hS B) (pack B a) (pack B b) ↔ Reach (Step S) a b := by
  constructor
  · intro h
    obtain ⟨c,hc,hr,he⟩:=packed_reach_reflect hS B h ha rfl
    have he':c=b:=pack_injective B hc hb he
    rwa [he'] at hr
  · exact lift_expanded hS B

def stripState {S : Instance} {w : Nat} (B : Bandwidth S w) (a : ExpandedState) :
    Node×(Nat→Nat×Nat) := ⟨.terminal (socketPort B a.pos),a.labels⟩

/-- Exact whole-path equivalence between the original expanded stateful
network and the fully specified strip channel graph. Crossings in this
graph have two independent channels, not a junction. -/
theorem strip_expanded_iff {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (ha : a.pos.valid S) (hb : b.pos.valid S) :
    Reach (PackedActual hS B) (stripState B a) (stripState B b) ↔ Reach (Step S) a b := by
  have h : Reach (PackedActual hS B) (stripState B a) (stripState B b) ↔
    Reach (PackedIdeal hS B) (pack B a) (pack B b) :=
    strip_reach_iff (fun i : PackedWire B=>i.val) (packed_disjoint hS B) (deviceRel B) (a:=pack B a) (z:=pack B b)
  exact h.trans (packed_reach_iff hS B ha hb)

def stripSolvable {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) : Prop :=
  ∃ bs,Reach (PackedActual hS B) (stripState B (initialExpanded S)) (stripState B ⟨.goal,bs⟩)

theorem strip_source_iff {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    stripSolvable hS B ↔ solvable S := by
  rw [←expansion_iff hS]
  constructor
  · rintro ⟨bs,hr⟩
    have h := (strip_expanded_iff hS B (a:=initialExpanded S) (b:=⟨.goal,bs⟩) hS.start hS.goal).mp hr
    exact ⟨⟨.goal,bs⟩,rfl,h⟩
  · rintro ⟨t,ht,hr⟩
    have ht' : t=⟨.goal,t.labels⟩ := by cases t; simp_all
    refine ⟨t.labels,?_⟩
    rw [←ht']
    have hvalid : t.pos.valid S := by rw [ht];exact hS.goal
    exact (strip_expanded_iff hS B (a:=initialExpanded S) (b:=t) hS.start hvalid).mpr hr

end HyperbolicBugma.PackedStripSemantics
