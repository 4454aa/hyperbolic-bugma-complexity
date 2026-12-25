import WireLiftTable
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport HyperbolicBugma.RecursivePhysical
set_option maxHeartbeats 4000000

theorem wire_shape {n l p q c : Nat} (hl : l<n) (hw : (p,q,c)∈wires (l+1==n)) :
    (p=2∧q=6 ∨ p=6∧q=2) ∨
    ((p=0∨p=3∨p=4∨p=7) ∧ (q=0∨q=3∨q=4∨q=7)) ∨
    (l+1<n ∧ ((p=3∨p=7)∧q=8 ∨ (p=0∨p=4)∧q=9 ∨
                p=8∧(q=3∨q=7) ∨ p=9∧(q=0∨q=4))) := by
  by_cases hb:l+1=n
  · rw [show (l+1==n)=true from beq_iff_eq.mpr hb] at hw
    simp [wires,sym] at hw
    rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all
  · rw [show (l+1==n)=false from beq_eq_false_iff_ne.mpr hb] at hw
    simp [wires,sym] at hw
    rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all <;> omega

end HyperbolicBugma.GlobalTransport
