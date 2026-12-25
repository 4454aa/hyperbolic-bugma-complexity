import RecursivePhysical
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.MacroTransport
set_option maxHeartbeats 1000000
structure RefWire where
  layer : Nat
  p : Nat
  q : Nat
  weight : Nat
  deriving DecidableEq, Repr, Inhabited

def RefWire.src (w : RefWire) := 8*w.layer+portCode w.p
def RefWire.dst (w : RefWire) := 8*w.layer+portCode w.q
def refWires : List RefWire := (List.range 4).flatMap (fun l=>
  (wires (l==3)).map (fun (p,q,c)=>⟨l,p,q,c⟩))
def refWireOf (u v : Nat) : Option RefWire := refWires.find? (fun w=>w.src==u && w.dst==v)

theorem refWire_member {w : RefWire} (hw : w∈refWires) :
    w.layer<4 ∧ (w.p,w.q,w.weight)∈wires (w.layer==3) := by
  obtain ⟨l,hl,hm⟩:=List.mem_flatMap.mp hw
  obtain ⟨⟨p,q,c⟩,hmem,rfl⟩:=List.mem_map.mp hm
  exact ⟨List.mem_range.mp hl,hmem⟩

theorem refWire_lookup {u v : Nat} {w : RefWire} (h : refWireOf u v=some w) :
    w∈refWires ∧ w.src=u ∧ w.dst=v := by
  unfold refWireOf at h
  have ha:=List.mem_of_find?_eq_some h
  have hb:=List.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq] at hb
  exact ⟨ha,hb.1,hb.2⟩

end HyperbolicBugma.GlobalTransport
