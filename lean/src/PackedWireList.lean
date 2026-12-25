import HubPacking
import GadgetEncoding
import StripRoutes
import StripSize
namespace HyperbolicBugma.PackedWireList
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.RouteContraction

def portValidB (S : Instance) (p : Port) : Bool :=
  match S.devices[p.block]? with
  | none=>false
  | some (.lock _)=>true
  | some .branch=>decide (p.side.val<3)

theorem portValidB_spec {S : Instance} {p : Port} : portValidB S p=true↔validPort S p := by
  unfold validPort isLock isBranch portValidB
  cases he : S.devices[p.block]? with
  | none=>simp [he]
  | some d=>cases d <;> simp [he]

def rawPorts (S : Instance) : List Port :=
  (List.range S.devices.size).flatMap (fun i=>(List.finRange 4).map (fun j=>⟨i,j⟩))

def ports (S : Instance) : List Port := (rawPorts S).filter (portValidB S)

theorem ports_spec {S : Instance} {p : Port} : p∈ports S↔validPort S p := by
  constructor
  · intro h
    exact portValidB_spec.mp (List.mem_filter.mp h).2
  · intro hp
    apply List.mem_filter.mpr
    refine ⟨?_,portValidB_spec.mpr hp⟩
    apply List.mem_flatMap.mpr
    refine ⟨p.block,List.mem_range.mpr (valid_block hp),?_⟩
    apply List.mem_map.mpr
    have hm : ∀ u : Fin 4, u∈List.finRange 4 := by decide
    exact ⟨p.side,hm p.side,by cases p; rfl⟩

theorem rawPorts_length (S : Instance) : (rawPorts S).length=4*S.devices.size := by
  unfold rawPorts
  rw [GadgetEncoding.flatMap_const_length _ _ 4 (by intro i; simp)]
  simp [Nat.mul_comm]

theorem ports_length (S : Instance) : (ports S).length≤4*S.devices.size := by
  unfold ports
  rw [←rawPorts_length]
  exact List.length_filter_le _ _

/-- An explicit one-orientation description of all connector edges.
Each pair is generated directly from the input, in the original order. -/
def socketPairs (S : Instance) : List (Socket×Socket) :=
  (ports S).map (fun p=>(.device p,.hub p 0)) ++
  S.matching.map (fun (p,q)=>(.hub p 1,.hub q 1)) ++
  [(.start,.hub S.start 2),(.goal,.hub S.goal 3)]

theorem socketPairs_length (S : Instance) :
    (socketPairs S).length=(ports S).length+S.matching.length+2 := by
  simp [socketPairs,Nat.add_assoc]

theorem pair_connector {S : Instance} {p : Socket×Socket} (hp : p∈socketPairs S) :
    Connector S p.1 p.2 := by
  simp only [socketPairs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp
  · rcases hp with hp|hp
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact Connector.spokeOut a (ports_spec.mp ha)
    · obtain ⟨⟨a,b⟩,hm,rfl⟩:=List.mem_map.mp hp
      exact Connector.mate a b (Or.inl hm)
  · rcases hp with rfl|rfl
    · exact Connector.startOut
    · exact Connector.goalOut

theorem connector_pair {S : Instance} {a b : Socket} (h : Connector S a b) :
    (a,b)∈socketPairs S∨(b,a)∈socketPairs S := by
  cases h with
  | spokeOut p hp=>
    left
    simp only [socketPairs,List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨p,ports_spec.mpr hp,rfl⟩))
  | spokeIn p hp=>
    right
    simp only [socketPairs,List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨p,ports_spec.mpr hp,rfl⟩))
  | mate p q hm=>
    rcases hm with h|h
    · left
      simp only [socketPairs,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨(p,q),h,rfl⟩))
    · right
      simp only [socketPairs,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨(q,p),h,rfl⟩))
  | startOut=>left; simp [socketPairs]
  | startIn=>right; simp [socketPairs]
  | goalOut=>left; simp [socketPairs]
  | goalIn=>right; simp [socketPairs]

def Witness {S : Instance} {w : Nat} (B : Bandwidth S w) (u : Wire (spanBound w)) : Prop :=
  ∃ a b,Connector S a b∧u.lo=socketPort B a∧u.hi=socketPort B b

theorem connectorWire_witness {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) : Witness B (connectorWire hS B h) := by
  rcases connectorWire_endpoints hS B h with ⟨hl,hh⟩|⟨hl,hh⟩
  · exact ⟨a,b,h,hl,hh⟩
  · exact ⟨b,a,connector_symm h,hl,hh⟩

theorem wire_ext {b : Nat} {u v : Wire b} (hl : u.lo=v.lo) (hh : u.hi=v.hi) : u=v := by
  cases u; cases v; simp_all

/-- Shared endpoints force identical canonical wires. This is the
socket-disjointness needed by the real strip channel subdivision. -/
theorem disjoint_of_ne {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {u v : Wire (spanBound w)} (hu : Witness B u) (hv : Witness B v) (hne : u≠v) :
    socketsDisjoint u v := by
  obtain ⟨a,b,hab,hal,hah⟩:=hu
  obtain ⟨c,d,hcd,hcl,hch⟩:=hv
  obtain ⟨ha,hb⟩:=connector_valid hS hab
  obtain ⟨hc,hd⟩:=connector_valid hS hcd
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hac := socketPort_injective B ha hc (hal.symm.trans (he.trans hcl))
    subst c
    have hbd := connector_unique hS hab hcd
    subst d
    exact hne (wire_ext (hal.trans hcl.symm) (hah.trans hch.symm))
  · intro he
    have had := socketPort_injective B ha hd (hal.symm.trans (he.trans hch))
    subst d
    have hbc := connector_unique hS hab (connector_symm hcd)
    subst c
    have hx:=u.ordered
    have hy:=v.ordered
    rw [hal,hah] at hx
    rw [hcl,hch] at hy
    omega
  · intro he
    have hbc := socketPort_injective B hb hc (hah.symm.trans (he.trans hcl))
    subst c
    have had := connector_unique hS (connector_symm hab) hcd
    subst d
    have hx:=u.ordered
    have hy:=v.ordered
    rw [hal,hah] at hx
    rw [hcl,hch] at hy
    omega
  · intro he
    have hbd := socketPort_injective B hb hd (hah.symm.trans (he.trans hch))
    subst d
    have hac := connector_unique hS (connector_symm hab) (connector_symm hcd)
    subst c
    exact hne (wire_ext (hal.trans hcl.symm) (hah.trans hch.symm))

def wires {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) : List (Wire (spanBound w)) :=
  (socketPairs S).attach.map (fun p=>connectorWire hS B (pair_connector p.property))

theorem wires_length {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    (wires hS B).length=(ports S).length+S.matching.length+2 := by
  simp [wires,socketPairs_length]

theorem wires_valid {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {u : Wire (spanBound w)} (hu : u∈wires hS B) : Witness B u := by
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp hu
  exact connectorWire_witness hS B (pair_connector p.property)

/-- The finite list contains every connector's canonical wire, including
the orientation-reversed descriptions. -/
theorem wires_cover {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {u : Wire (spanBound w)} (hu : Witness B u) : u∈wires hS B := by
  obtain ⟨a,b,hab,hal,hah⟩:=hu
  rcases connector_pair hab with hp|hp
  · let p : {p // p∈socketPairs S}:=⟨(a,b),hp⟩
    let v:=connectorWire hS B (pair_connector p.property)
    have hv : v∈wires hS B := List.mem_map.mpr ⟨p,by simp,rfl⟩
    have he : u=v := by
      apply Classical.byContradiction
      intro hn
      have hd:=disjoint_of_ne hS B ⟨a,b,hab,hal,hah⟩ (wires_valid hS B hv) hn
      rcases connectorWire_endpoints hS B (pair_connector p.property) with ⟨hl,hh⟩|⟨hl,hh⟩
      · exact hd.1 (hal.trans hl.symm)
      · exact hd.2.1 (hal.trans hh.symm)
    rwa [he]
  · let p : {p // p∈socketPairs S}:=⟨(b,a),hp⟩
    let v:=connectorWire hS B (pair_connector p.property)
    have hv : v∈wires hS B := List.mem_map.mpr ⟨p,by simp,rfl⟩
    have he : u=v := by
      apply Classical.byContradiction
      intro hn
      have hd:=disjoint_of_ne hS B ⟨a,b,hab,hal,hah⟩ (wires_valid hS B hv) hn
      rcases connectorWire_endpoints hS B (pair_connector p.property) with ⟨hl,hh⟩|⟨hl,hh⟩
      · exact hd.2.1 (hal.trans hh.symm)
      · exact hd.1 (hal.trans hl.symm)
    rwa [he]

/-- Wire identity is by the canonical two physical sockets, not by an
arbitrary occurrence in an input list. Thus even input duplicates cannot
create an extra channel, and the list is an executable finite cover. -/
abbrev PackedWire {S : Instance} {w : Nat} (B : Bandwidth S w) :=
  {u : Wire (spanBound w) // Witness B u}

theorem packed_disjoint {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {u v : PackedWire B} (hne : u≠v) : socketsDisjoint u.val v.val := by
  apply disjoint_of_ne hS B u.property v.property
  intro he
  exact hne (Subtype.ext he)

def actualSubdivision {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    Subdivision (PackedWire B) Node Port :=
  subdivision Subtype.val (packed_disjoint hS B)

theorem wires_total_length {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    ((wires hS B).map edgeLength).sum≤
      (4*S.devices.size+S.matching.length+2)*(14*spanBound w+29) := by
  have h:=StripSize.total_length_bound (wires hS B)
  apply Nat.le_trans h
  apply Nat.mul_le_mul_right
  rw [wires_length]
  have hport:=ports_length S
  omega

theorem wires_encoded_length {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    ((wires hS B).map edgeLength).sum≤
      (4*(GadgetEncoding.encode S).length)*(14*spanBound w+29) := by
  apply Nat.le_trans (wires_total_length hS B)
  apply Nat.mul_le_mul_right
  have hlen:=(GadgetEncoding.encode_length_bounds hS).1
  rw [GadgetEncoding.words_length] at hlen
  omega

end HyperbolicBugma.PackedWireList
