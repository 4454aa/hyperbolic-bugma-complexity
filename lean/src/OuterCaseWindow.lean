import OuterCases
import OuterCaseChartCore
import GoalSupportWindow
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomTransport
set_option maxHeartbeats 1000000

theorem worldFree_window {kind : WindowKind} {n : Nat} (hn : 3≤n) (hg : kind.good n)
    {x : Vec} (hx : kind.query x) : worldFree (parkedN 4) x ↔ worldFree (parkedN n) ((kind.chart n).pt x) := by
  obtain ⟨_,hp,he,hv⟩:=window_obstructions hn hg hx
  rw [←parked_reference] at hp
  unfold worldFree
  exact and_congr (not_congr hp) (and_congr (not_congr he) (not_congr hv))

theorem goalFree_window {kind : WindowKind} {n : Nat} {x : Vec} (hx : kind.query x) :
    goalFree x ↔ goalFree ((kind.chart n).pt x) := by
  unfold goalFree
  exact and_congr (not_congr (goal_window_eq (n:=n) hx).symm) (not_congr (goal_support_window_eq (n:=n) hx).symm)

/-- Geometric direction classification transfers across every certified
periodic window, including the two exceptional goal corridor checks.
All five point tests and swept points use the exact same chart motion. -/
theorem worldActionCase_chart {kind : WindowKind} {n : Nat} (hn : 3≤n) (hg : kind.good n)
    {F : Frame} {d : Fin 4} (H : WorldActionCase 4 F d)
    (hquery : ∀ x∈wordPoints F d.val,kind.query x) : WorldActionCase n ((kind.chart n).frm F) d := by
  apply WorldActionCase.ofCore
  apply worldCase_chart_core (kind.chart n) H.toCore
  intro x hx
  have h:=window_obstructions hn hg (hquery x hx)
  rw [parked_reference]
  exact h
end HyperbolicBugma.GlobalTransport
