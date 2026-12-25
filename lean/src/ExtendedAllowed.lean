import RootRepresentatives
import WireCertificateDirect
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances
/-- The single-slab group requires its genuinely smaller window rather
than the two-slab test. Other groups use the existing exact chart test. -/
def extendedAllowed (gi : Nat) (x : Vec) : Bool :=
  if gi==6 then decide (middleZone x) else windowQuery groups[gi]! x

theorem extended_allowed_query {kind : WindowKind} {gi : Nat}
    (hclass : gi∈repClass kind) {x : Vec} (hx : extendedAllowed gi x=true) :
    kind.query x := by
  cases kind with
  | first=>
    have hne : gi≠6 := by simp [repClass,firstGroups] at hclass;omega
    have H := (first_group_ready hclass).2
    exact H x (by simpa [extendedAllowed,hne] using hx)
  | middle j=>
    have hne : gi≠6 := by simp [repClass,middleGroups] at hclass;omega
    have H := (middle_group_ready hclass j).2
    exact H x (by simpa [extendedAllowed,hne] using hx)
  | single j=>
    have he : gi=6 := by simpa [repClass,singleGroups] using hclass
    subst gi
    change middleZone x
    exact of_decide_eq_true (by simpa [extendedAllowed] using hx)
  | last=>
    have hne : gi≠6 := by simp [repClass,lastGroups] at hclass;omega
    have H := (last_group_ready hclass).2
    exact H x (by simpa [extendedAllowed,hne] using hx)

end HyperbolicBugma.GlobalTransport
