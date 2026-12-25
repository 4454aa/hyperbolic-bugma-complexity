import RowChart
import PeriodicAtlas
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
theorem periodic_frame_gram_at {n p : Nat} (hp : p<(pFrames n).size) :
    gramValid (pFrames n)[p]! =true := by
  apply List.all_eq_true.mp (periodic_gram n)
  rw [getElem!_pos (pFrames n) p hp]
  simpa [pFrames] using Array.mem_toList.mpr (Array.getElem_mem hp)

end HyperbolicBugma.GlobalTransport
