import ActualIndexedWideRoute
import TaggedVacant
import PackedGoalGap
import AtlasReindex
import PackedOpenCover
namespace HyperbolicBugma.PackedWideRouteData
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.PackedWideAt HyperbolicBugma.PackedOpenCover HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.PackedLabels
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ActualIndexedWideRoute HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.LockedInventory HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.TaggedVacant HyperbolicBugma.PriorityAtlas HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.LocalGeometry
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.MetricDiscretization HyperbolicBugma.LongLock
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges

theorem indexed_wide_point {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {x:Vec}
    (H:∃ p<(packedAtlas G hI B).size,(packedAtlas G hI B)[p]!.c0=x∧WideAt (packedAtlas G hI B) p):
    ∃ p,(fromFrames (packedAtlas G hI B)).index.get? x=some p∧WideAt (packedAtlas G hI B) p := by
  let fs:=packedAtlas G hI B
  obtain ⟨p,hp,hc,hw⟩:=H
  have hx:x∈fs.toList.map Frame.c0:=by
    refine List.mem_map.mpr ⟨fs[p]!,?_,hc⟩
    rw [getElem!_pos fs p hp]; exact Array.mem_toList.mpr (Array.getElem_mem hp)
  obtain ⟨q,hq⟩:=center_index_exists hx
  have Hq:=indexed_center hq
  have hn:(fs.toList.map Frame.c0).Nodup:=by
    dsimp [fs]; unfold packedAtlas
    exact priority_nodup (native_base_nodup S hI B)
  have he:p=q:=array_center_inj hn hp Hq.1 (hc.trans Hq.2.1.symm)
  subst q
  exact ⟨p,hq,hw⟩

theorem tag_node_exists {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Nat} {x:Vec}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? x=some p)
    (H:∃ z,(x,z)∈labelRecords G hI B) :
    ∃ n,nodeAt G hI B p 0=some n := by
  obtain ⟨z,hz⟩:=H
  obtain ⟨hb,hc,_⟩:=indexed_center hp
  unfold nodeAt
  rw [if_pos hb,hc]
  cases he:((labelRecords G hI B).find? fun t=>t.1==x) with
  | none=>have hh:=List.find?_eq_none.mp he (x,z) hz;simp at hh
  | some r=>exact ⟨r.2,rfl⟩

theorem packed_route_data {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬HyperbolicBugma.SampleMargins.closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    {u z:Vec} {xs:List Vec} (P:Route originalEdge u z xs)
    (H:∀ x∈xs, (∃ p<(packedAtlas G hI B).size,(packedAtlas G hI B)[p]!.c0=x∧WideAt (packedAtlas G hI B) p) ∧
      (∃ n,(x,n)∈labelRecords G hI B))
    (Hgoal:∀ x∈xs,∀ p j,(fromFrames (packedAtlas G hI B)).index.get? x=some p→
      InBall (packedAtlas G hI B) p j→j≠e∧j≠v)
    {p q:Nat} (hp:(fromFrames (packedAtlas G hI B)).index.get? u=some p)
    (hq:(fromFrames (packedAtlas G hI B)).index.get? z=some q):
    WideRoute (packedAtlas G hI B) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q (xs.length-1) :=by
  apply indexed_wide_route (fun F hF=>packed_frame_valid G hI B hF) P _ hp hq
  intro x hx
  obtain ⟨k,hk,hw⟩:=indexed_wide_point G hI B (H x hx).1
  obtain ⟨n,hn⟩:=tag_node_exists G hI B hk (H x hx).2
  refine ⟨k,hk,hw,?_⟩
  intro j hj
  obtain ⟨he,hv⟩:=Hgoal x hx k j hk hj
  exact tagged_vacant G hFar hI B Hw hn hj he hv

end HyperbolicBugma.PackedWideRouteData
