import Std
namespace HyperbolicBugma.MirrorPorts

def reflect (o h : Nat) : Nat := (o%4+4-h%4)%4
def mirrorAction (d : Nat) : Nat := (4-d%4)%4

theorem reflect_lt (o h : Nat) : reflect o h<4 := by unfold reflect; omega
theorem mirrorAction_lt (d : Nat) : mirrorAction d<4 := by unfold mirrorAction; omega
theorem mirrorAction_involutive {d : Nat} (hd : d<4) : mirrorAction (mirrorAction d)=d := by unfold mirrorAction; omega
theorem reflect_involutive (o : Nat) {h : Nat} (hh : h<4) : reflect o (reflect o h)=h := by unfold reflect; omega
theorem reflect_relative (o h d : Nat) :
    reflect o ((h+d)%4)=(reflect o h+mirrorAction d)%4 := by unfold reflect mirrorAction; omega

theorem reflect_transport (op oq h hd d : Nat) (hh : h<4) (ht : hd<4) (hD : d<4) :
    (reflect op h+reflect oq hd+4-reflect op d)%4=
      reflect oq ((h+hd+4-d)%4) := by unfold reflect; omega

theorem reflect_back_heading (o hd d : Nat) (hh : hd<4) (hD : d<4) :
    (reflect o hd+4-mirrorAction d)%4 = reflect o ((hd+4-d)%4) := by unfold reflect mirrorAction; omega

theorem reflect_reverse (o h : Nat) :
    reflect o ((h+2)%4)=(reflect o h+2)%4 := by unfold reflect; omega

theorem reflect_same (o : Nat) {h k : Nat} (hh : h<4) (hk : k<4) :
    reflect o h=reflect o k ↔ h=k := by
  constructor
  · intro h'
    have h'':=congrArg (reflect o) h'
    simpa [reflect_involutive o hh,reflect_involutive o hk] using h''
  · intro h'; rw [h']

theorem mirrorAction_0 : mirrorAction 0=0 := by decide
theorem mirrorAction_1 : mirrorAction 1=3 := by decide
theorem mirrorAction_2 : mirrorAction 2=2 := by decide
theorem mirrorAction_3 : mirrorAction 3=1 := by decide

end HyperbolicBugma.MirrorPorts
