import TimerTransportInventory
import WorldFootprint
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
set_option maxHeartbeats 1000000

/-- No restriction on first/middle/last slab: exact geometric
nonintersection with all parked positions and the true goal pair
implies the entire chosen action sees only the carried roles and zeros. -/
theorem world_clear_general {n p h e eh v vh : Nat} {get : Nat→Seed} {F : Frame}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : gramValid F=true) (ho : det F=Phi.one) (P : FramePose n F p h) (d : Fin 4)
    (H : ∀ x∈worldFootprint F d,x∉parkedN n ∧ x≠goalCells[0]! ∧ x≠goalCells[1]!) :
    ∀ j∈actionFootprint (timerInitialGeometry n) p h d.val,
      clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j := by
  intro j hj
  obtain ⟨hjB,hm⟩:=world_footprint_actual hf ho P d hj
  obtain ⟨hpark,he,hv⟩:=H _ hm
  refine ⟨by simpa [timerInitialGeometry,periodic_rows_size] using hjB,?_,?_,inventory_none_from_geometry hn hg hG hpark he hv⟩
  · intro he';subst j;exact he hG.2.2.2.2.1
  · intro he';subst j;exact hv hG.2.2.2.2.2.1
end HyperbolicBugma.GlobalTransport
