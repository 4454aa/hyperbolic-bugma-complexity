import PackedReadyPose
import PackedEdgeWideRoute
import PackedSiteWideRoute
import PackedPrefixStraight
import PackedSiteOrientation
import StraightCarrierBackward
import FullAtlasStepLaws
namespace HyperbolicBugma.PackedAtCenterTransport
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.PackedEdgeRouteData HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripStockCore HyperbolicBugma.LongLock
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.SampleMargins HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.FermiGridSides
open HyperbolicBugma.LockedInventory HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas HyperbolicBugma.GramInverse
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.CarrierActions HyperbolicBugma.Segments
open HyperbolicBugma.LocalGeometry HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedEdgeWideRoute HyperbolicBugma.PackedSiteWideRoute
open HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.RealFirstCompose
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

theorem packed_valid_laws {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) (hp:0<(packedAtlas G hI B).size):
    let fs:=packedAtlas G hI B
    (fs.toList.map Frame.c0).Nodup ∧ (∀ i<fs.size,gramValid fs[i]! =true) ∧
      (∀ i<fs.size,det fs[i]! =Phi.one) ∧ StepLaws (fullG fs):=by
  let fs:=packedAtlas G hI B
  have hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hv:∀ i<fs.size,frameValid fs[i]!:=by
    intro i hi
    apply packed_frame_valid G hI B
    change fs[i]!∈fs.toList
    rw [getElem!_pos fs i hi];exact Array.mem_toList.mpr (Array.getElem_mem hi)
  exact ⟨hn,fun i hi=>(hv i hi).1,fun i hi=>(hv i hi).2.1,
    full_step_laws hp hn (fun i hi=>(hv i hi).1) (fun i hi=>(hv i hi).2.1)⟩

theorem atcenter_wide {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock}
    (Hw:WellStock (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh))
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {s:State} {a b:Vec} (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s a)
    {q n:Nat} (hq:(fromFrames (packedAtlas G hI B)).index.get? b=some q)
    (Hroute:∀ p,(fromFrames (packedAtlas G hI B)).index.get? a=some p→
      WideRoute (packedAtlas G hI B) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q n):
    ∃ t,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t b ∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨p,h,x,xh,rfl,hp,C,Hfree,Hfree'⟩:=make_at H
  obtain ⟨hn,hg,hd,HL⟩:=packed_valid_laws G hI B (by have :=(indexed_center hp).1;omega)
  obtain ⟨j,y,yh,Hpath,Hcar,Hy,Hy'⟩:=wide_route_lift hn hg hd HL Hw Hgoal (Hroute p hp) C ⟨Hfree,Hfree'⟩
  exact ⟨_,⟨q,j,y,yh,rfl,hq,Hcar,Hy,Hy'⟩,Hpath⟩

end HyperbolicBugma.PackedAtCenterTransport
