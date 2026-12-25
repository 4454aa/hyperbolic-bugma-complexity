import PrivateHubExpansion
namespace HyperbolicBugma.HubPacking
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.RouteContraction

/-- We may retain the holes in the source ordering. Anchor each seven-slot
device block at seven times the rank of its port zero, instead of sorting
device minima and packing them. This yields the same constant span bound
7(3w+1), and at most 28 times the original number of devices. It also
avoids needing any sorting or tie-breaking in the block expansion. -/
def reprPort (p : Port) : Port := ⟨p.block,0⟩

theorem repr_valid {S : Instance} {p : Port} (hp : validPort S p) :
    validPort S (reprPort p) := by
  rcases hp with hl|hb
  · exact Or.inl hl
  · exact Or.inr ⟨hb.1,by change 0<3; decide⟩

theorem repr_rank_span {S : Instance} {w : Nat} (B : Bandwidth S w) {p : Port}
    (hp : validPort S p) :
    B.rank (reprPort p)≤B.rank p+w ∧ B.rank p≤B.rank (reprPort p)+w := by
  by_cases he:reprPort p=p
  · rw [he]; omega
  · exact B.span ⟨repr_valid hp,hp,he,Or.inl rfl⟩

theorem matching_rank_span {S : Instance} {w : Nat} (hS : Valid S)
    (B : Bandwidth S w) {p q : Port} (hm : matched S p q) :
    B.rank (reprPort p)≤B.rank (reprPort q)+3*w ∧
    B.rank (reprPort q)≤B.rank (reprPort p)+3*w := by
  obtain ⟨hp,hq,hne⟩:=hS.matching_valid hm
  have h₁:=repr_rank_span B hp
  have h₂:=repr_rank_span B hq
  have h₃:=B.span ⟨hp,hq,hne,Or.inr hm⟩
  omega

def slotOffset : Socket→Nat
  | .device _=>0
  | .hub p _=>1+p.side.val
  | .start=>5
  | .goal=>6

def localSide : Socket→Fin 4
  | .device p=>p.side
  | .hub _ u=>u
  | .start=>0
  | .goal=>0

theorem slotOffset_lt (a : Socket) : slotOffset a<7 := by
  cases a <;> simp [slotOffset]
  omega

def socketPort {S : Instance} {w : Nat} (B : Bandwidth S w) (a : Socket) : Port :=
  ⟨7*B.rank (reprPort (collapse S a))+slotOffset a,localSide a⟩

theorem collapse_valid {S : Instance} {a : Socket} (ha : a.valid S) :
    validPort S (collapse S a) := by
  cases a <;> exact ha

private theorem descriptor_inj {S : Instance} {a b : Socket}
    (ho : (collapse S a).block=(collapse S b).block)
    (hf : slotOffset a=slotOffset b) (hs : localSide a=localSide b) : a=b := by
  cases a with
  | device p=>
    cases b with
    | device q=>
      have hq : p=q := by
        cases p; cases q
        simp_all [collapse,localSide]
      subst q
      rfl
    | hub q u=>simp [slotOffset] at hf; omega
    | start=>simp [slotOffset] at hf
    | goal=>simp [slotOffset] at hf
  | hub p u=>
    cases b with
    | device q=>simp [slotOffset] at hf
    | hub q v=>
      have hside : p.side=q.side := by
        apply Fin.ext
        simp [slotOffset] at hf
        omega
      have hp : p=q := by
        cases p; cases q
        simp_all [collapse]
      subst q
      simp only [localSide] at hs
      subst v
      rfl
    | start=>
      have hp:=p.side.isLt
      simp [slotOffset] at hf
      omega
    | goal=>
      have hp:=p.side.isLt
      simp [slotOffset] at hf
      omega
  | start=>
    cases b with
    | device q=>simp [slotOffset] at hf
    | hub q u=>
      have hq:=q.side.isLt
      simp [slotOffset] at hf
      omega
    | start=>rfl
    | goal=>simp [slotOffset] at hf
  | goal=>
    cases b with
    | device q=>simp [slotOffset] at hf
    | hub q u=>
      have hq:=q.side.isLt
      simp [slotOffset] at hf
      omega
    | start=>simp [slotOffset] at hf
    | goal=>rfl

theorem socketPort_injective {S : Instance} {w : Nat} (B : Bandwidth S w)
    {a b : Socket} (ha : a.valid S) (hb : b.valid S)
    (he : socketPort B a=socketPort B b) : a=b := by
  have he' : 7*B.rank (reprPort (collapse S a))+slotOffset a=
      7*B.rank (reprPort (collapse S b))+slotOffset b := congrArg Port.block he
  have h₁:=slotOffset_lt a
  have h₂:=slotOffset_lt b
  have hr : B.rank (reprPort (collapse S a))=B.rank (reprPort (collapse S b)) := by omega
  have hf : slotOffset a=slotOffset b := by omega
  have hp:=B.injective (repr_valid (collapse_valid ha)) (repr_valid (collapse_valid hb)) hr
  have ho' := congrArg (fun z : Port=>z.block) hp
  have ho : (collapse S a).block=(collapse S b).block := by simpa [reprPort] using ho'
  exact descriptor_inj (S:=S) ho hf (congrArg Port.side he)

theorem socketPort_bound {S : Instance} {w : Nat} (B : Bandwidth S w)
    {a : Socket} (ha : a.valid S) : (socketPort B a).block<28*S.devices.size := by
  have h₁:=B.bounded _ (repr_valid (collapse_valid ha))
  have h₂:=slotOffset_lt a
  change 7*B.rank (reprPort (collapse S a))+slotOffset a<28*S.devices.size
  omega

def spanBound (w : Nat) := 7*(3*w+1)
theorem connector_rank_span {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) :
    B.rank (reprPort (collapse S a))≤B.rank (reprPort (collapse S b))+3*w ∧
    B.rank (reprPort (collapse S b))≤B.rank (reprPort (collapse S a))+3*w := by
  cases h with
  | mate p q hm=>exact matching_rank_span hS B hm
  | spokeOut=>simp [collapse]
  | spokeIn=>simp [collapse]
  | startOut=>simp [collapse]
  | startIn=>simp [collapse]
  | goalOut=>simp [collapse]
  | goalIn=>simp [collapse]

theorem connector_block_span {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) :
    (socketPort B a).block≤(socketPort B b).block+spanBound w ∧
    (socketPort B b).block≤(socketPort B a).block+spanBound w := by
  have h₁:=connector_rank_span hS B h
  have h₂:=slotOffset_lt a
  have h₃:=slotOffset_lt b
  change 7*B.rank (reprPort (collapse S a))+slotOffset a≤7*B.rank (reprPort (collapse S b))+slotOffset b+7*(3*w+1) ∧
    7*B.rank (reprPort (collapse S b))+slotOffset b≤7*B.rank (reprPort (collapse S a))+slotOffset a+7*(3*w+1)
  omega

theorem connector_socket_ne {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) : socketPort B a≠socketPort B b := by
  intro he
  have hv:=connector_valid hS h
  exact connector_ne hS h (socketPort_injective B hv.1 hv.2 he)

/-- Every concrete connector is a valid input wire for the already
verified constant-row strip construction. Order by the physical socket
x-coordinate to canonicalize the two directed descriptions. -/
def connectorWire {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) : Wire (spanBound w) :=
  if hlt : x (socketPort B a)<x (socketPort B b) then
    ⟨socketPort B a,socketPort B b,hlt,(connector_block_span hS B h).2⟩
  else
    have hgt : x (socketPort B b)<x (socketPort B a) := by
      have hne : x (socketPort B a)≠x (socketPort B b) :=
        fun he=>connector_socket_ne hS B h (x_inj he)
      omega
    ⟨socketPort B b,socketPort B a,hgt,(connector_block_span hS B h).1⟩

theorem connectorWire_endpoints {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) :
    (connectorWire hS B h).lo=socketPort B a ∧ (connectorWire hS B h).hi=socketPort B b ∨
    (connectorWire hS B h).lo=socketPort B b ∧ (connectorWire hS B h).hi=socketPort B a := by
  unfold connectorWire
  split <;> simp

theorem connectorWire_bounded {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) :
    (connectorWire hS B h).lo.block<28*S.devices.size ∧
    (connectorWire hS B h).hi.block<28*S.devices.size := by
  have hv:=connector_valid hS h
  rcases connectorWire_endpoints hS B h with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb]
    exact ⟨socketPort_bound B hv.1,socketPort_bound B hv.2⟩
  · rw [ha,hb]
    exact ⟨socketPort_bound B hv.2,socketPort_bound B hv.1⟩

/-- The row allocation is bounded without any dependence on the instance
size, including the private hubs and start/goal spurs. -/
theorem connectorWire_row_bound {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : Socket} (h : Connector S a b) :
    4≤row (connectorWire hS B h) ∧ row (connectorWire hS B h)≤4*(spanBound w+1)+3 :=
  row_bounds _

end HyperbolicBugma.HubPacking
