import HaloGraph
import GaugeStepCore
import StraightFrames
import PeriodicOrientation
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames

set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def atlasG (fs : Array Frame) := atlasGeometry (fromFrames fs)

theorem atlas_step_semantics {fs : Array Frame} {p d q td : Nat}
    (hs : step (atlasG fs) p d=some (q,td)) :
    p<fs.size ∧ d<4 ∧ q<fs.size ∧ td<4 ∧
    (fromFrames fs).index.get? ((neighborsOf fs[p]!)[d]!)=some q ∧
    fs[q]!.c0=(nextFrame fs[p]! d).c0 := by
  have hp : p<fs.size := by
    by_cases h : p<fs.size
    · exact h
    · have hp : fs.size≤p := by omega
      have hh : (fromFrames fs).rows.size≤p := by simpa [fromFrames] using hp
      simp [atlasG,atlasGeometry,step,Array.getElem?_eq_none hh] at hs
  have hp' : p<(fromFrames fs).rows.size := by simpa [fromFrames] using hp
  change step (atlasGeometry (fromFrames fs)) p d=some (q,td) at hs
  rw [step_at _ hp'] at hs
  cases hL : (fromFrames fs).rows[p]!.links[d]! with
  | none=>simp [hL] at hs
  | some y=>
    have he : y=q ∧ (d+(fromFrames fs).rows[p]!.orient[d]!)%4=td := by simpa [hL] using hs
    obtain ⟨heq,hteq⟩:=he
    subst y
    have hd : d<4 := by
      by_cases h : d<4
      · exact h
      · have hd : 4≤d := by omega
        have hh : (fromFrames fs).rows[p]!.links.length≤d := by rw [row_links_len _ _ hp];omega
        simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none hh] at hL
    have hi:=row_link_lookup fs p hp hd
    rw [row_neighbors_eq fs p hp,hL] at hi
    have hc:=indexed_center hi.symm
    refine ⟨hp,hd,hc.1,by omega,hi.symm,?_⟩
    rw [←neighbor_index fs[p]! ⟨d,hd⟩]
    exact hc.2.1


end HyperbolicBugma.HaloTransport
