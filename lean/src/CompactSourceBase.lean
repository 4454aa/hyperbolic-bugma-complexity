import CompactProtectedRows
import CompactIndexCore
import ProtectedSweep
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] lockRows

theorem compact_source_size : compactFrames.size=lockRows.size := by simp [compactFrames]

theorem compact_source_frame {p : Nat} (hp : p<compactFrames.size) :
    frameOf lockRows[p]! = compactFrames[p]! := by
  have hpr : p<lockRows.size := by simpa [compact_source_size] using hp
  unfold compactFrames
  rw [getElem!_pos (lockRows.map frameOf) p (by simpa using hpr),Array.getElem_map,←getElem!_pos lockRows p hpr]

theorem compact_source_base {p : Nat} (hp : p<compactFrames.size) (d h : Nat) (x : Vec) :
    baseTransform lockRows[p]! d h x=baseTransform (fromFrames compactFrames).rows[p]! d h x := by
  rw [fastRow_at _ _ hp]
  simp only [baseTransform,frameOf_fastRow,compact_source_frame hp]


end HyperbolicBugma.GlobalTransport
