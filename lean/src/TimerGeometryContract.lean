import CompactSweepContract
import PeriodicInitialStock
import PeriodicCutCore
import GaugeAction
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.ReadAudit HyperbolicBugma.PushFrame HyperbolicBugma.GuardedScan
set_option maxRecDepth 10000
attribute [local irreducible] compactGeometry compactIndex lockRows
/-- Both exact actual geometry contracts needed by the checked step theorem.
    Any completion of longer sweeps is admitted, since the strengthened
    certified query predicate forces all consumed k to be 1 or 2. -/
theorem timer_geometry_contract {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry} (hrows : g'.rows=(periodicAtlas n).rows)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      g'.sweep p d h k=some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h)) :
    DirectionMatchOff (normalizedCompactD (b==1)) (fun q=>compactR q=true)
      (compactIndex n l b) (compactOff n l b) (normalizedCompactGeometry (b==1)) g' ∧
    SweepMatchOff (compactStrongSweepQ (b==1)) (compactIndex n l b) (compactOff n l b)
      (normalizedCompactGeometry (b==1)) g' := by
  exact ⟨compact_direction_contract hn hl hb hrows,compact_sweep_guard_contract hn hl hb hsweep⟩

theorem timer_short_geometry_sweep (n : Nat) :
    ∀ p d h k,k=1∨k=2 →
      (timerInitialGeometry n).sweep p d h k =
      some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h) := by
  intro p d h k hk
  rcases hk with rfl|rfl <;> simp [timerInitialGeometry]

theorem timer_short_geometry_contract {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) :
    DirectionMatchOff (normalizedCompactD (b==1)) (fun q=>compactR q=true)
      (compactIndex n l b) (compactOff n l b) (normalizedCompactGeometry (b==1)) (timerInitialGeometry n) ∧
    SweepMatchOff (compactStrongSweepQ (b==1)) (compactIndex n l b) (compactOff n l b)
      (normalizedCompactGeometry (b==1)) (timerInitialGeometry n) :=
  timer_geometry_contract hn hl hb rfl (timer_short_geometry_sweep n)
end HyperbolicBugma.GlobalTransport
