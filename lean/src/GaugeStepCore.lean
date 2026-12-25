import GaugeDirections
import RaySteps
import ProtectedRows
import EmptyFastBridge
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport HyperbolicBugma.CanonicalFrame HyperbolicBugma.RayPaths

set_option maxHeartbeats 0

theorem gauge_neighbor_shift (F H : Frame) (j : Fin 4) (rev : Bool) {d : Nat} (hd : d<4) :
    (neighborsOf (compose (compose F H) (dihedralFrame j rev)))[inverseGauge j rev d]! =
      shift F ((neighborsOf H)[d]!) := by
  rw [dihedral_neighbor _ _ _ (inverseGauge_lt _ _ _),gauge_inverse _ _ hd,neighbors_shift]
  exact list_map_get! _ _ (by simpa [neighborsOf] using hd)

theorem neighbor_find_unique (F : Frame) (hf : gramValid F=true) {d : Nat} (hd : d<4) {x : Vec}
    (hx : (neighborsOf F)[d]! = x) :
    (neighborsOf F).findIdx? (fun v=>v==x)=some d := by
  have hl : (neighborsOf F).length=4 := by simp [neighborsOf]
  have hi : d<(neighborsOf F).length := by omega
  apply List.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨hi,?_,?_⟩
  · rw [getElem!_pos (neighborsOf F) d hi] at hx
    simp [hx]
  · intro k hk
    have hkl : k<(neighborsOf F).length := by omega
    have hk4 : k<4 := by omega
    cases e : ((neighborsOf F)[k] == x) with
    | false => simp
    | true =>
      have he := beq_iff_eq.mp e
      have hne : (neighborsOf F)[k]! = (neighborsOf F)[d]! := by
        rw [getElem!_pos (neighborsOf F) k hkl,he,hx]
      have hnext : (nextFrame F k).c0=(nextFrame F d).c0 := by
        rw [←neighbor_index F ⟨k,hk4⟩,←neighbor_index F ⟨d,hd⟩]
        exact hne
      have h := congrArg Fin.val (neighbor_injective F hf ⟨k,hk4⟩ ⟨d,hd⟩ hnext)
      simp at h
      omega

theorem atlas_step_none (fs : Array Frame) (sw : Nat→Nat→Nat→Nat→Option (List Event))
    {p d : Nat} (hp : p<fs.size) (hd : d<4)
    (hn : (fromFrames fs).index.get? ((neighborsOf fs[p]!)[d]!)=none) :
    step ⟨(fromFrames fs).rows,sw⟩ p d=none := by
  have hrow : p<(fromFrames fs).rows.size := by simpa [fromFrames] using hp
  have hl := row_link_lookup fs p hp hd
  rw [row_neighbors_eq fs p hp,hn] at hl
  simp only [step,Array.getElem?_eq_getElem hrow,bind,Option.bind]
  rw [←getElem!_pos (fromFrames fs).rows p hrow,hl]

theorem atlas_step_some (fs : Array Frame) (sw : Nat→Nat→Nat→Nat→Option (List Event))
    {p d q back : Nat} (hp : p<fs.size) (hd : d<4) (hb : back<4)
    (hlink : (fromFrames fs).index.get? ((neighborsOf fs[p]!)[d]!)=some q)
    (hg : gramValid fs[q]! = true)
    (hback : (neighborsOf fs[q]!)[back]! = fs[p]!.c0) :
    step ⟨(fromFrames fs).rows,sw⟩ p d=some (q,(back+2)%4) := by
  have hrow : p<(fromFrames fs).rows.size := by simpa [fromFrames] using hp
  have hl := row_link_lookup fs p hp hd
  rw [row_neighbors_eq fs p hp,hlink] at hl
  have hor : (fromFrames fs).rows[p]!.orient[d]! = (back+6-d)%4 := by
    rw [fastRow_at _ _ hp]
    change ((List.range 4).map (fun i=>match ((neighborsOf fs[p]!).map (fun v=>(fromFrames fs).index.get? v))[i]! with
      |none=>0
      |some q=>(((neighborsOf fs[q]!).findIdx? (fun v=>v==fs[p]!.c0)).getD 0+6-i)%4))[d]! = _
    rw [list_map_get! _ _ (by simpa using hd)]
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_range,hd,if_pos,Option.getD_some]
    rw [←List.getElem!_eq_getElem?_getD]
    rw [list_map_get! _ _ (by simpa [neighborsOf] using hd),hlink]
    simp only [neighbor_find_unique _ hg hb hback,Option.getD_some]
  simp only [step,Array.getElem?_eq_getElem hrow,bind,Option.bind]
  rw [←getElem!_pos (fromFrames fs).rows p hrow,hl]
  simp [hor]
  omega

end HyperbolicBugma.GlobalGeometry
