import PackedEdgeLift
import PackedSiteWideRoute
import GoalSiteFacts
namespace HyperbolicBugma.PackedBlankLift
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
open HyperbolicBugma.PackedEdgeLift HyperbolicBugma.PackedSiteWideRoute HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedWireComposition
open HyperbolicBugma.FermiVerticalRoute HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedGridPlan
set_option maxHeartbeats 150000
attribute [local irreducible] packedAtlas lockFamily fullG

theorem wire_site_active {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {p q:Point}
    (H:WireEdge u p q):p∈sites hI B∧dirOf p q∈activeSides hI B p:=by
  obtain ⟨E,hE,hEU,HI⟩:=wire_edge_owned hI B H
  have hs:=all_edges_at_sites hI B hE
  have ha:=edge_incidence hI B hE
  rcases HI with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨unique_mem.mpr (h1 ▸ hs.1),by simpa [h1,h2] using ha.1⟩
  · refine ⟨unique_mem.mpr (h2 ▸ hs.2),?_⟩
    rw [←h2,←h1,dirOf_reverse E.adjacent]
    exact ha.2

theorem blank_bidir {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.plain) (hng:p≠socketSite B .goal) {d:Fin 4} (hd:d∈activeSides hI B p):
    let A:=AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks
    let a:=anchor p.1 (S.row p.2)
    let b:=socketCell G p d
    (∀ s,A s a→∃ t n,A t b∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)∧
    (∀ s,A s b→∃ t n,A t a∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  intro A a b
  let xs:List Vec:=(emptySpoke (G.horiz p.2) d).map (shift (macroFrame p.1 (S.row p.2)))
  have P:Route HyperbolicBugma.ActualCenterRoute.originalEdge a b xs:=blank_grid_route G p.1 p.2 d
  constructor
  · intro s H
    obtain ⟨t,Ht,Hpath⟩:=wide_lift_at G hFar hI B (n:=xs.length-1) Hgoal H (by
      intro pi hi
      obtain ⟨qi,hqi,_⟩:=indexed_wide_point G hI B (blank_route_data G hI B hp hr hd (route_end P)).1
      exact ⟨qi,hqi,blank_subroute G hFar hI B Hw he hv hp hr hng hd P (fun x hx=>hx) hi hqi⟩)
    exact ⟨t,_,Ht,Hpath⟩
  · intro s H
    have Q:=reverse_route_exact P
    obtain ⟨t,Ht,Hpath⟩:=wide_lift_at G hFar hI B (n:=xs.reverse.length-1) Hgoal H (by
      intro pi hi
      obtain ⟨qi,hqi,_⟩:=indexed_wide_point G hI B (blank_route_data G hI B hp hr hd (route_start P)).1
      exact ⟨qi,hqi,blank_subroute G hFar hI B Hw he hv hp hr hng hd Q (fun x hx=>List.mem_reverse.mp hx) hi hqi⟩)
    exact ⟨t,_,Ht,Hpath⟩

theorem plain_transit {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {u:PackedWire B} {p q r:Point} (hr:siteRole hI B p=.plain) (H:WireEdge u p q) (K:WireEdge u p r) {s:State}
    (Hpose:PortPose G hFar hI B e eh v vh stocks s p q):
    ∃ t n,PortPose G hFar hI B e eh v vh stocks t p r∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨hp,ha⟩:=wire_site_active hI B H
  obtain ⟨_,hb⟩:=wire_site_active hI B K
  by_cases hg:p=socketSite B .goal
  · subst p
    have hs:=goal_active_exact hI B
    -- exact activeSides proof below
    have hd:dirOf (socketSite B .goal) q=dirOf (socketSite B .goal) r:=by rw [hs] at ha hb;simp at ha hb;exact ha.trans hb.symm
    refine ⟨s,0,?_,.nil _⟩
    unfold PortPose at Hpose ⊢
    rwa [←hd]
  · obtain ⟨x,n,Hx,Hpath⟩:=(blank_bidir G hFar hI B Hw he hv Hgoal hp hr hg ha).2 s Hpose
    obtain ⟨t,m,Ht,Hpath'⟩:=(blank_bidir G hFar hI B Hw he hv Hgoal hp hr hg hb).1 x Hx
    exact ⟨t,n+m,Ht,path_append Hpath Hpath'⟩

end HyperbolicBugma.PackedBlankLift
