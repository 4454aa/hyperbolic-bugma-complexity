import CompactProtectedRows
import CompactIndexCore
import EmptyFastBridge
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] lockRows

theorem compact_step_data {g : Geometry} (hg : g.rows=lockRows) {p d : Nat}
    (hp : p<compactFrames.size) (hd : d<4) :
    step g p d=((fromFrames compactFrames).index.get? ((neighborsOf compactFrames[p]!)[d]!)).map
      (fun q=>(q,(d+(fromFrames compactFrames).rows[p]!.orient[d]!)%4)) := by
  rw [HyperbolicBugma.ReadAudit.compact_step_eq hg hp hd]
  change step (HyperbolicBugma.EmptyFastBridge.atlasGeometry (fromFrames compactFrames)) p d=_
  have hpr : p<(fromFrames compactFrames).rows.size := by simpa [fromFrames] using hp
  rw [HyperbolicBugma.EmptyFastBridge.step_at _ hpr,row_link_lookup _ _ hp hd,row_neighbors_eq _ _ hp]

theorem compact_step_none_index {g : Geometry} (hg : g.rows=lockRows) {p d : Nat}
    (hp : p<compactFrames.size) (hd : d<4) (h : step g p d=none) :
    (fromFrames compactFrames).index.get? ((neighborsOf compactFrames[p]!)[d]!)=none := by
  rw [compact_step_data hg hp hd] at h
  generalize hh : (fromFrames compactFrames).index.get? ((neighborsOf compactFrames[p]!)[d]!)=o at h ⊢
  cases o with
  | none=>rfl
  | some r=>cases h

theorem compact_step_some_index {g : Geometry} (hg : g.rows=lockRows) {p d q h : Nat}
    (hp : p<compactFrames.size) (hd : d<4) (hs : step g p d=some (q,h)) :
    (fromFrames compactFrames).index.get? ((neighborsOf compactFrames[p]!)[d]!)=some q := by
  rw [compact_step_data hg hp hd] at hs
  generalize hh : (fromFrames compactFrames).index.get? ((neighborsOf compactFrames[p]!)[d]!)=o at hs ⊢
  cases o with
  | none=>cases hs
  | some r=>exact congrArg Option.some (congrArg Prod.fst (Option.some.inj hs))

end HyperbolicBugma.GlobalTransport
