import LongSharedBatch0
import LongSharedBatch1
import LongSharedBatch2
import LongSharedBatch3
import LongActualVisitBase
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.LongLock
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem longStrictAll (b : Nat) (hb : b<4) : longSharedBatchAudit b=true := by
  have hh : b=0∨b=1∨b=2∨b=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · exact longSharedBatch0_verified
  · exact longSharedBatch1_verified
  · exact longSharedBatch2_verified
  · exact longSharedBatch3_verified

theorem longCertified {r : Stock} {i : Nat} {rev : Bool} {s : State}
    (hr : r∈inventory) (hi : i<4) (hs : rootState r i rev=some s) :
    CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
  intro w k d hw hc hd hskip
  exact long_all_certified longStrictAll hr hi hs hw hc hd hskip

/-- Public entry for any actual protected long lock, all finite source
certificates already checked. -/
theorem longActualContext {A ts G r i rev s Root Cut}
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
    (cut : ∀ s t,related (fun q=>lockR19 q=true)
       (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→LongLock.isCut s=Cut t) :
    ActualLockContextBase A ts G r i rev s Root Cut :=
  ⟨geom,rows,sweep,stock,port,root,relate,size,longStrictAll,sentinel,cut⟩

end HyperbolicBugma.GuardGeometry
