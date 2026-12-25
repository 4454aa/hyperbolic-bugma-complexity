import WireProjectionAll
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport HyperbolicBugma.RecursivePhysical

def tripLiftCheck (w : RefWire) (r : Nat) : Bool :=
  expected.any (fun t=> t.src==2*w.src+r && t.dst==some (2*w.dst) && t.cost≤2*w.weight)
theorem refLift_checked : refWires.all (fun w=>tripLiftCheck w 0 && tripLiftCheck w 1)=true := by native_decide

theorem lift_trip {w : RefWire} (hw : w∈refWires) {r : Nat} (hr : r<2) :
    ∃ c,c≤2*w.weight ∧ (⟨2*w.src+r,some (2*w.dst),c⟩:Trip)∈expected := by
  have h:=List.all_eq_true.mp refLift_checked w hw
  simp only [Bool.and_eq_true] at h
  have hr' : r=0∨r=1 := by omega
  have ht:tripLiftCheck w r=true:=by rcases hr' with rfl|rfl;exact h.1;exact h.2
  obtain ⟨t,hm,he⟩:=List.any_eq_true.mp ht
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨hs,hd⟩,hc⟩:=he
  cases t with
  | mk src dst cost =>
    simp only [Trip.src,Trip.dst,Trip.cost] at hs hd hc
    subst src;subst dst
    exact ⟨cost,hc,hm⟩

end HyperbolicBugma.GlobalTransport
