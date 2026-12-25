import TimerFootprintCore
import PeriodicCutCore
import AtlasGraphPieces2
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.HaloTransport HyperbolicBugma.EmptyFastBridge
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem timer_step_laws {n : Nat} (hp : 0<(pFrames n).size) : StepLaws (timerInitialGeometry n) := by
  have hn:=pFrames_nodup n
  have hg:∀ p<(pFrames n).size,gramValid (pFrames n)[p]! =true:=fun _ h=>periodic_frame_gram_at h
  have ho:∀ p<(pFrames n).size,det (pFrames n)[p]! =Phi.one:=fun _ h=>periodic_orientation_at h
  refine ⟨by simpa [timerInitialGeometry,periodic_rows_size] using hp,?_,?_,?_,?_,?_,?_⟩
  · intro p d q td hs
    exact (atlas_step_semantics (show step (atlasG (pFrames n)) p d=some (q,td) from hs)).2.2.2.1
  · intro p d q td hs
    exact atlas_no_loop hg (show step (atlasG (pFrames n)) p d=some (q,td) from hs)
  · intro p d e q td te hd he hs ht
    exact atlas_inject_ports hg hd he (show step (atlasG (pFrames n)) p d=some (q,td) from hs)
      (show step (atlasG (pFrames n)) p e=some (q,te) from ht)
  · intro p d q td hs
    exact atlas_reciprocal hn hg ho (show step (atlasG (pFrames n)) p d=some (q,td) from hs)
  · intro p d q td e a ah b bh hqa hq ha hb
    exact atlas_triangle_free hn hg hqa
      (show step (atlasG (pFrames n)) p d=some (q,td) from hq)
      (show step (atlasG (pFrames n)) p e=some (a,ah) from ha)
      (show step (atlasG (pFrames n)) q b=some (a,bh) from hb)
  · intro p d h
    change some (LongLock.contacts (periodicAtlas n).rows events1 p d h)=some (eventsAt (periodicAtlas n).rows p d h)
    rw [←contacts_canonical]
    rfl

end HyperbolicBugma.GlobalTransport
