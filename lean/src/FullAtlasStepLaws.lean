import FullAtlasGeometry
import AtlasGraphPieces2
import AtlasReciprocal

namespace HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.HaloTransport HyperbolicBugma.EmptyFastBridge HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness

/-- The exact full atlas of any nonempty finite set of distinct positively
oriented valid original grid cells obeys all physical graph laws needed
by the actual transport theorem; no periodic timer assumption remains. -/
theorem full_step_laws {fs : Array Frame} (hp:0<fs.size)
    (hn:(fs.toList.map Frame.c0).Nodup)
    (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one) :
    StepLaws (fullG fs) := by
  refine ⟨by simpa [full_rows,fromFrames] using hp,?_,?_,?_,?_,?_,full_sweep1 fs⟩
  · intro p d q td hs
    exact (full_step_semantics hs).2.2.2.1
  · intro p d q td hs
    exact atlas_no_loop hg ((full_step fs p d).symm.trans hs)
  · intro p d e q td te hd he hs ht
    exact atlas_inject_ports hg hd he ((full_step fs p d).symm.trans hs) ((full_step fs p e).symm.trans ht)
  · intro p d q td hs
    obtain ⟨x,hx⟩:=atlas_reciprocal hn hg ho ((full_step fs p d).symm.trans hs)
    exact ⟨x,(full_step fs q ((td+2)%4)).trans hx⟩
  · intro p d q td e a ah b bh hqa hq ha hb
    exact atlas_triangle_free hn hg hqa
      ((full_step fs p d).symm.trans hq) ((full_step fs p e).symm.trans ha)
      ((full_step fs q b).symm.trans hb)

end HyperbolicBugma.FullAtlasStepLaws
