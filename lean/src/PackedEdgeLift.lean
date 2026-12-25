import PackedWireComposition
import PackedEdgeWideRoute
import PackedGoalFarFinish
namespace HyperbolicBugma.PackedEdgeLift
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGoalFarRay
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGoalFarFinish
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma.EndpointReadyReduction
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedWireList
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedWireComposition HyperbolicBugma.PackedEdgeWideRoute
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.PackedEdgeRouteData HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.WideRouteLift HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiGridSides HyperbolicBugma.GramInverse HyperbolicBugma.BoardTransport HyperbolicBugma.HaloTransport
open HyperbolicBugma.IncidentLabels HyperbolicBugma.PackedSiteBox
set_option maxHeartbeats 150000
attribute [local irreducible] packedAtlas lockFamily fullG

theorem wide_lift_at {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} {s:State} {a b:Vec} {n:Nat}
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s a)
    (Hroute:∀ p,(fromFrames (packedAtlas G hI B)).index.get? a=some p→∃ q,
      (fromFrames (packedAtlas G hI B)).index.get? b=some q ∧ WideRoute (packedAtlas G hI B)
        (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q n):
    ∃ t,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t b ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  let fs:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  let stock:=stationary L Stock.entities stocks e eh v vh
  obtain ⟨p,h,a',ah,rfl,hi,C,hp,ha⟩:=H
  obtain ⟨q,hq,hr⟩:=Hroute p hi
  have Hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ i<fs.size,frameValid fs[i]!:=by intro i hi;apply packed_frame_valid G hI B;rw [getElem!_pos fs i hi];exact Array.mem_toList.mpr (Array.getElem_mem _)
  have Hg:∀ i<fs.size,gramValid fs[i]! =true:=fun i hi=>(hvalid i hi).1
  have Hd:∀ i<fs.size,det fs[i]! =Phi.one:=fun i hi=>(hvalid i hi).2.1
  have Laws:=full_step_laws (by have hh:p<fs.size:=(indexed_center hi).1;omega :0<fs.size) Hn Hg Hd
  obtain ⟨h',b',bh,Hpath,C',Hfree⟩:=wide_route_lift Hn Hg Hd Laws (stationary_well L Stock.entities stocks e eh v vh) Hgoal hr C ⟨hp,ha⟩
  exact ⟨_,⟨q,h',b',bh,rfl,hq,C',Hfree⟩,Hpath⟩

theorem edge_lift {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {u:PackedWire B} {p q:Point} (H:WireEdge u p q) {s:State}
    (Hpose:PortPose G hFar hI B e eh v vh stocks s p q):
    ∃ t n,PortPose G hFar hI B e eh v vh stocks t q p∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨E,hE,hEU,HI⟩:=wire_edge_owned hI B H
  have hG:=wire_edge_geom H
  obtain ⟨xs,P,Hmem⟩:∃ xs,Route HyperbolicBugma.ActualCenterRoute.originalEdge (socketCell G p (dirOf p q)) (socketCell G q (dirOf q p)) xs∧
      ∀ x∈xs,x∈linkedCells G E.src E.dst :=by
    rcases HI with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨linkedCells G p q,by simpa [dirOf_reverse hG] using linked_route G hG,by intro x hx;simpa [h1,h2] using hx⟩
    · have hg:=grid_edge_symm hG
      exact ⟨(linkedCells G q p).reverse,by simpa [dirOf_reverse hg] using reverse_route_exact (linked_route G hg),by intro x hx;simpa [h1,h2] using List.mem_reverse.mp hx⟩
  obtain ⟨t,Ht,Hpath⟩:=wide_lift_at G hFar hI B (n:=xs.length-1) Hgoal Hpose (by
    intro pi hi
    obtain ⟨qi,hqi,_⟩:=indexed_wide_point G hI B (edge_route_data G hI B hE (Hmem _ (route_end P))).1
    exact ⟨qi,hqi,edge_subroute G hFar hI B Hw he hv hE P Hmem hi hqi⟩)
  exact ⟨t,_,Ht,Hpath⟩

end HyperbolicBugma.PackedEdgeLift
