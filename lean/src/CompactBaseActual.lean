import CompactGaugeFast
import GaugeSweepBase
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.FullState HyperbolicBugma.MirrorPorts
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactFrames lockFrame compactIndex

theorem periodic_rows_as_frames (n : Nat) : (periodicAtlas n).rows=(fromFrames (pFrames n)).rows := rfl

theorem compact_base_mirrored {n l b p d h : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4) (hh : h<4) (hodd : (h+d)%2=1) (v : Vec) :
    baseTransform (periodicAtlas n).rows[compactIndex n l b p]! (compactHeading n l b p d) (compactHeading n l b p h) v =
      shift (lockFrame l b) (baseTransform (fromFrames compactFrames).rows[p]! d h v) := by
  have hframe:=compact_frame_at hn hl hb hp.1 hp.2
  rw [periodic_rows_as_frames,fastRow_at _ _ hframe.1,fastRow_at _ _ hp.1]
  exact gauge_sweep_base (lockFrame l b) compactFrames[p]! _ _ (compactGauge n l b p) (b==1) ⟨d,hd⟩ ⟨h,hh⟩
    (frameOf_fastRow _ _ _ _) ((frameOf_fastRow _ _ _ _).trans (compact_gauge_frame hn hl hb hp)) hodd v


end HyperbolicBugma.GlobalTransport
