import NetworkPortIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic

theorem allowed_port_query {kind : WindowKind} {l k : Nat} (hl : kind.allowedLayer l) (hk : k<8) (front : Bool) :
    kind.query (portPoint front l k) := by
  cases kind with
  | first=>
    have h : l=0∨l=1 := by change l≤1 at hl;omega
    rcases h with rfl|rfl
    · exact Or.inl (port_first_zone hk front)
    · exact Or.inr (port_middle_zone hk front)
  | middle j=>
    change l=1∨l=2 at hl
    rcases hl with rfl|rfl
    · exact Or.inl (port_middle_zone hk front)
    · exact Or.inr (by rw [show 2=1+1 by rfl,port_point_inverse];exact port_middle_zone hk front)
  | single j=>
    change l=1 at hl
    subst l
    exact port_middle_zone hk front
  | last=>
    change l=2∨l=3 at hl
    rcases hl with rfl|rfl
    · exact Or.inl (by rw [show 2=1+1 by rfl,port_point_inverse];exact port_middle_zone hk front)
    · exact Or.inr (by rw [show 3=2+1 by rfl,port_point_inverse];exact port_last_zone hk front)

theorem periodic_port_slot {n : Nat} {T : Network} (hT : buildPeriodic n=some T)
    {l k r : Nat} (hl : l<n) (hk : k<8) (hr : r<2)
    {a b : Nat} (hp : portPosePair n l k=some (a,b)) :
    (T.ports[2*(8*l+k)+r]!/4)<(pFrames n).size ∧
    (pFrames n)[T.ports[2*(8*l+k)+r]!/4]!.c0=portPoint false l k := by
  rw [periodic_ports_value hT hl hk r hr hp]
  obtain ⟨i,j,hi,hi',hc,hj,_,ha,hb⟩:=posesOf_sound (fs:=pFrames n) hp
  split
  · rw [ha,show (4*i+j)/4=i by omega]
    exact ⟨hi',hc⟩
  · rw [hb,show (4*i+(j+2)%4)/4=i by omega]
    exact ⟨hi',hc⟩

theorem periodic_port_slot' {n : Nat} {T : Network} (hT : periodicReference=some T)
    {U : Network} (hU : buildPeriodic n=some U) (hn : 3≤n) {l k r : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2) :
    (U.ports[2*(8*l+k)+r]!/4)<(pFrames n).size ∧
    (pFrames n)[U.ports[2*(8*l+k)+r]!/4]!.c0=portPoint false l k := by
  obtain ⟨⟨a,b⟩,hp⟩:=periodic_port_exists hT hn hl hk
  exact periodic_port_slot hU hl hk hr hp

theorem reference_port_slot {T : Network} (hT : periodicReference=some T) {l k r : Nat}
    (hl : l<4) (hk : k<8) (hr : r<2) :
    (T.ports[2*(8*l+k)+r]!/4)<(pFrames 4).size ∧
    (pFrames 4)[T.ports[2*(8*l+k)+r]!/4]!.c0=portPoint false l k :=
  periodic_port_slot' hT (buildPeriodic_reference hT) (by omega) hl hk hr

/-- Each reference group is supported in the indicated window. Groups 6/9
occupy just one middle slab; group 9 is a shifted copy of group 6. -/
instance (kind : WindowKind) (l : Nat) : Decidable (kind.allowedLayer l) := by cases kind <;> unfold WindowKind.allowedLayer <;> infer_instance
def groupAllowed (kind : WindowKind) (g : List Nat) : Prop := ∀ i∈g, i<32 ∧ kind.allowedLayer (i/8)

instance : Inhabited WindowKind := ⟨.first⟩
def groupKinds : List WindowKind :=
  [.first,.first,.first,.first,.first,.middle 0,.single 0,.middle 0,.last,.middle 0,.last,.last,.last]

-- Group 9 uses the two-middle window when checked at reference depth four.
theorem group_allowed_checked :
    (List.range 13).all (fun i=>groups[i]!.all (fun p=>decide (p<32∧(groupKinds[i]!).allowedLayer (p/8))))=true := by
  native_decide

end HyperbolicBugma.GlobalTransport
