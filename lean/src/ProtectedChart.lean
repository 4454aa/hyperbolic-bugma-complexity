import RowChart
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep

/-- A finite protected coordinate window. No condition is imposed on
    the extra cells outside the window, or on their number. -/
structure ProtectedEmbed (A : ChartMove) (fs ts : Array Frame) (Q : Vec→Prop) : Prop where
  sourceNodup : (fs.toList.map Frame.c0).Nodup
  targetNodup : (ts.toList.map Frame.c0).Nodup
  membership : ∀ x,Q x→(x∈fs.toList.map Frame.c0 ↔ A.pt x∈ts.toList.map Frame.c0)
  copyFrame : ∀ F∈fs.toList,Q F.c0→A.frm F∈ts.toList

namespace ProtectedEmbed
variable {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
def slot (A : ChartMove) (fs ts : Array Frame) := reindex fs ts A.pt

theorem injective (h : ProtectedEmbed A fs ts Q) :
    ∀ i j,slot A fs ts i=slot A fs ts j→i=j :=
  reindex_injective h.sourceNodup A.inj

theorem query (h : ProtectedEmbed A fs ts Q) {x : Vec} (hx : Q x) :
    (fromFrames ts).index.get? (A.pt x)=((fromFrames fs).index.get? x).map (slot A fs ts) :=
  reindex_query (h.membership _ hx)

theorem frame (h : ProtectedEmbed A fs ts Q) {i : Nat} (hi : i<fs.size)
    (hx : Q fs[i]!.c0) :
    slot A fs ts i<ts.size ∧ ts[slot A fs ts i]! = A.frm fs[i]! := by
  apply reindex_frame h.targetNodup hi (A.center _)
  apply h.copyFrame _ _ hx
  rw [getElem!_pos fs i hi]
  exact Array.mem_toList.mpr (Array.getElem_mem hi)

theorem row (h : ProtectedEmbed A fs ts Q) {i : Nat} (hi : i<fs.size)
    (hc : Q fs[i]!.c0) (hn : ∀ q∈neighborsOf fs[i]!,Q q) :
    rowChartMatch A (slot A fs ts) (fromFrames fs).rows[i]!
      (fromFrames ts).rows[slot A fs ts i]! := by
  have hf := h.frame hi hc
  rw [fastRow_at _ _ hi,fastRow_at _ _ hf.1,hf.2]
  apply fastRow_chart
  · intro q hq
    exact h.query (hn q hq)
  · intro q hq k hk
    have hh:=indexed_center (fs:=fs) hk
    have hq' : Q fs[k]!.c0 := by rw [hh.2.1]; exact hn q hq
    exact (h.frame hh.1 hq').2

/-- The window can always be narrowed. -/
theorem restrict (h : ProtectedEmbed A fs ts Q) {P : Vec→Prop}
    (hp : ∀ q,P q→Q q) : ProtectedEmbed A fs ts P :=
  ⟨h.sourceNodup,h.targetNodup,fun q hq=>h.membership q (hp q hq),
    fun f hm hf=>h.copyFrame f hm (hp f.c0 hf)⟩
end ProtectedEmbed

end HyperbolicBugma.GlobalGeometry
