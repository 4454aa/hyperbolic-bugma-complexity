import LongSharedBatch0
import LongSharedBatch1
import LongSharedBatch2
import LongSharedBatch3
import LongStrictAll
import LongActualVisitSome
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.LongLock
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Public entry for any actual protected long lock, all finite source
certificates already checked. -/
theorem longActualContextSome {A ts G r i rev s Root Cut}
    (geom : ProtectedEmbed A lockFrames ts lockQ19)
    (rows : G.rows=(fromFrames ts).rows)
    (sweep : ∀ p d h k,k=1∨k=2 →
      G.sweep p d h k=some (contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h))
    (stock : r∈inventory) (port : i<4) (root : rootState r i rev=some s)
    (relate : related (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s Root)
    (size : longGeometry.rows.size≤G.rows.size)
    (sentinel : ∃ e eh v vh, Sentinel G Root e eh v vh ∧
      ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) e ∧
      ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) v)
    (cut : ∀ s t,lockR19 s.player=true→related (fun q=>lockR19 q=true)
       (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→LongLock.isCut s=Cut t) :
    ActualLockContext A ts G r i rev s Root Cut :=
  ⟨geom,rows,sweep,stock,port,root,relate,size,longStrictAll,sentinel,cut⟩

end HyperbolicBugma.GuardGeometry
