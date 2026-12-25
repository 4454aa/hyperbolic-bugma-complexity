import WorldFootprint
import TimerTransportInventory
import GoalSupportWindow
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.LockCheck
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra HyperbolicBugma.GoalSpur
set_option maxHeartbeats 1000000

theorem world_first_clear {n p h e eh v vh : Nat} {get : Nat→Seed} {F : Frame}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : gramValid F=true) (ho : det F=Phi.one) (P : FramePose n F p h) (d : Fin 4)
    (H : ∀ x∈worldFootprint F d,nonpos (forward seam0.v x) ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]!) :
    ∀ j∈actionFootprint (timerInitialGeometry n) p h d.val,
      clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j := by
  intro j hj
  obtain ⟨hjB,hm⟩:=world_footprint_actual hf ho P d hj
  obtain ⟨hz,hpark,he,hv⟩:=H _ hm
  have hx : firstQuery (pFrames n)[j]!.c0 := Or.inl hz
  have hnot : (pFrames n)[j]!.c0∉parkedN n := by
    intro hk
    exact hpark ((window_parked_iff (kind:=WindowKind.first) hn (by trivial) hx).mpr hk)
  refine ⟨by simpa [timerInitialGeometry,periodic_rows_size] using hjB,?_,?_,inventory_none_from_geometry hn hg hG hnot he hv⟩
  · intro he';subst j;exact he hG.2.2.2.2.1
  · intro he';subst j;exact hv hG.2.2.2.2.2.1
end HyperbolicBugma.GlobalTransport
