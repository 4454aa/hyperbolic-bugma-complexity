import ProtectedChart
import WindowTransport
import LongLockCore
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.GlobalTransport

def lockFrames : Array Frame :=
  (unionFrames HyperbolicBugma.LongLock.cells
    [HyperbolicBugma.CrossingTransport.sentinel,HyperbolicBugma.CrossingTransport.sentinelHeart]).toArray

def crossFrames : Array Frame :=
  (unionFrames HyperbolicBugma.CrossingTransport.crossingCells
    [HyperbolicBugma.CrossingTransport.sentinel,HyperbolicBugma.CrossingTransport.sentinelHeart]).toArray

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem lock_actual_rows : HyperbolicBugma.LongLock.longGeometry.rows=(fromFrames lockFrames).rows := by native_decide
theorem crossing_actual_rows : HyperbolicBugma.CrossingTransport.crossingGeometry.rows=(fromFrames crossFrames).rows := by native_decide
theorem lock_nodup : (lockFrames.toList.map Frame.c0).Nodup := by native_decide
theorem crossing_nodup : (crossFrames.toList.map Frame.c0).Nodup := by native_decide

theorem atlas_row_size (fs : Array Frame) : (fromFrames fs).rows.size=fs.size := by simp [fromFrames]

/-- A protected row determines the full actual directional movement
   including its transported heading, not merely an empty pose graph. -/
theorem ProtectedEmbed.actual_step {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
    (h : ProtectedEmbed A fs ts Q) {g g' : Geometry}
    (hg : g.rows=(fromFrames fs).rows) (hg' : g'.rows=(fromFrames ts).rows)
    {i d : Nat} (hi : i<fs.size) (hd : d<4)
    (hc : Q fs[i]!.c0) (hn : ∀ q∈neighborsOf fs[i]!,Q q) :
    step g' (ProtectedEmbed.slot A fs ts i) d =
      (step g i d).map (fun p=>(ProtectedEmbed.slot A fs ts p.1,p.2)) := by
  have hm := h.row hi hc hn
  have hf := h.frame hi hc
  have hsi : i<g.rows.size := by rw [hg,atlas_row_size]; exact hi
  have hsj : ProtectedEmbed.slot A fs ts i<g'.rows.size := by rw [hg',atlas_row_size]; exact hf.1
  have hr := rowChart_link_at hm (by rw [row_links_len fs i hi]; exact hd)
  have ho := hm.2.2.2
  unfold step
  simp only [Array.getElem?_eq_getElem hsi,Array.getElem?_eq_getElem hsj,bind,Option.bind]
  rw [← getElem!_pos g.rows i hsi,← getElem!_pos g'.rows _ hsj,hg,hg',hr,ho]
  cases (fromFrames fs).rows[i]!.links[d]! <;> rfl

end HyperbolicBugma.GlobalGeometry
