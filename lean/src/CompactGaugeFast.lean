import CompactGaugeSign
import PeriodicOrientationVerified
import GaugeStepCore
import GaugeChoice
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactFrames pFrames compactIndex lockFrame

def compactSlot (p : Nat) : Prop := p<compactFrames.size ∧ compactFrames[p]!.c0∈compactCore

def compactGauge (n l b : Nat) (p : Nat) : Fin 4 :=
  chooseGauge (compose (lockFrame l b) compactFrames[p]!) (pFrames n)[compactIndex n l b p]! (b==1)

theorem compact_gauge_frame {n l b p : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hp : compactSlot p) :
    (pFrames n)[compactIndex n l b p]! =
      compose (compose (lockFrame l b) compactFrames[p]!) (dihedralFrame (compactGauge n l b p) (b==1)) := by
  exact chooseGauge_correct _ _ _ (compact_frame_sign hn hl hb hp.1 hp.2 slab_orientation_verified)

def compactHeading (n l b p d : Nat) := inverseGauge (compactGauge n l b p) (b==1) d

theorem compact_neigh_at {n l b p d : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hp : compactSlot p) (hd : d<4) :
    (neighborsOf (pFrames n)[compactIndex n l b p]!)[compactHeading n l b p d]! =
      shift (lockFrame l b) ((neighborsOf compactFrames[p]!)[d]!) := by
  rw [compact_gauge_frame hn hl hb hp]
  exact gauge_neighbor_shift _ _ _ _ hd

theorem compact_query_slot {x : Vec} {q : Nat} (hx : compactQuery x)
    (hq : (fromFrames compactFrames).index.get? x=some q) : compactSlot q := by
  have hi := indexed_center (fs:=compactFrames) hq
  refine ⟨hi.1,?_⟩
  rw [hi.2.1]
  rcases hx with h|h
  · exact h
  · have hm := List.all_eq_true.mp compact_wall_unavailable x h
    have ht : x ∈ compactFrames.toList.map Frame.c0 := List.mem_map.mpr ⟨_,hi.2.2,hi.2.1⟩
    rw [List.contains_iff_mem.mpr ht] at hm
    contradiction

end HyperbolicBugma.GlobalTransport
