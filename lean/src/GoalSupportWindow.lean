import PeriodicNetwork
import StockWindows
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem goal_heart_zone_light : nonpos (forward seam0.v goalCells[1]!) := by native_decide

/-- The terminal 101 support, like the enemy itself, never appears
or disappears under a legitimate periodic chart. -/
theorem goal_support_window_eq {kind : WindowKind} {n : Nat} {x : Vec} (hx : kind.query x) :
    (kind.chart n).pt x=goalCells[1]! ↔ x=goalCells[1]! := by
  cases kind with
  | first=>rfl
  | middle j=>
    change middleQuery x at hx
    change (chartPower j).pt x=goalCells[1]! ↔ x=goalCells[1]!
    rw [chartPower_pt]
    constructor <;> intro he
    · have hp:=middle_query_grows hx j
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)
    · have hp:=middle_query_grows hx 0
      rw [show iterate frame 0 x=x by rfl,he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)
  | single j=>
    change middleZone x at hx
    change (chartPower j).pt x=goalCells[1]! ↔ x=goalCells[1]!
    rw [chartPower_pt]
    constructor <;> intro he
    · have hp:=zone_growth hx.1 j
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)
    · have hp:=zone_growth hx.1 0
      rw [show iterate frame 0 x=x by rfl,he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)
  | last=>
    change lastQuery x at hx
    change (chartPower (n-3)).pt (shift inverse x)=goalCells[1]! ↔ x=goalCells[1]!
    rw [chartPower_pt]
    have hg : grows (shift inverse x) := by rcases hx with h|h;exact h.1;exact h.1
    constructor <;> intro he
    · have hp:=zone_growth hg (n-3)
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)
    · have hp:=zone_growth hg 1
      have he' : iterate frame 1 (shift inverse x)=x := by simp [iterate,shift_inverse_r]
      rw [he',he] at hp
      exact False.elim (pos_not_nonpos hp goal_heart_zone_light)

/-- Every possible fixed obstruction is invariant in a protected chart:
walls via WindowKind.mem_iff, dormant stock via window_parked_iff,
and the genuine terminal pair separately. -/
theorem window_obstructions {kind : WindowKind} {n : Nat} (hn : 3≤n) (hg : kind.good n)
    {x : Vec} (hx : kind.query x) :
    (x∈periodicMap 4 ↔ (kind.chart n).pt x∈periodicMap n) ∧
    (x∈parkedCells ↔ (kind.chart n).pt x∈parkedN n) ∧
    (x=goalCells[0]! ↔ (kind.chart n).pt x=goalCells[0]!) ∧
    (x=goalCells[1]! ↔ (kind.chart n).pt x=goalCells[1]!) :=
  ⟨WindowKind.mem_iff hg hx,window_parked_iff hn hg hx,(goal_window_eq hx).symm,(goal_support_window_eq hx).symm⟩

end HyperbolicBugma.GlobalTransport
