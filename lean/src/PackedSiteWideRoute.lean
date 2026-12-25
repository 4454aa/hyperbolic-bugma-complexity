import PackedSiteRouteGap
import PackedEdgeRouteData
namespace HyperbolicBugma.PackedSiteWideRoute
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
open HyperbolicBugma.LockedInventory
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

open HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedSiteRouteGap HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.PackedQueryExact HyperbolicBugma.FermiVerticalRoute
theorem blank_subroute {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {P:Point} (hP:P∈sites hI B) (hr:siteRole hI B P=.plain)
    (hng:P≠socketSite B .goal) {i:Fin 4} (hi:i∈activeSides hI B P)
    {a b:Vec} {xs:List Vec} (R:Route originalEdge a b xs)
    (H:∀ x∈xs,x∈(emptySpoke (G.horiz P.2) i).map (shift (macroFrame P.1 (S.row P.2))))
    {p q:Nat} (hp:(fromFrames (packedAtlas G hI B)).index.get? a=some p)
    (hq:(fromFrames (packedAtlas G hI B)).index.get? b=some q):
    WideRoute (packedAtlas G hI B) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q (xs.length-1) :=by
  refine @packed_route_data S G hFar I w hI B e eh v vh stocks Hw a b xs R ?_ ?_ p q hp hq
  · exact fun x hx=>blank_route_data G hI B hP hr hi (H x hx)
  · intro x hx k j hk hj
    obtain ⟨u,hu,heq⟩:=List.mem_map.mp (H x hx)
    have Hbox:BoxTube S P.1 P.2 x:=heq ▸ blank_center_box G hI B hi hu
    exact @site_box_goal_ball S G I w hI B P hng x Hbox k j e v hk he hv hj

theorem arm_subroute {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {P:Point} (hP:P∈sites hI B) {lock:Bool} (hr:siteRole hI B P=roleOf lock)
    (hng:P≠socketSite B .goal) (i:Fin 4)
    {a b:Vec} {xs:List Vec} (R:Route originalEdge a b xs)
    (H:∀ x∈xs,x∈((G.device P.2 lock).arms i).map (shift (macroFrame P.1 (S.row P.2))))
    {p q:Nat} (hp:(fromFrames (packedAtlas G hI B)).index.get? a=some p)
    (hq:(fromFrames (packedAtlas G hI B)).index.get? b=some q):
    WideRoute (packedAtlas G hI B) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q (xs.length-1) :=by
  refine @packed_route_data S G hFar I w hI B e eh v vh stocks Hw a b xs R ?_ ?_ p q hp hq
  · exact fun x hx=>arm_route_data G hI B hP hr i (H x hx)
  · intro x hx k j hk hj
    obtain ⟨u,hu,heq⟩:=List.mem_map.mp (H x hx)
    have Hbox:BoxTube S P.1 P.2 x:=heq ▸ arm_center_box G hI B i hu
    exact @site_box_goal_ball S G I w hI B P hng x Hbox k j e v hk he hv hj

end HyperbolicBugma.PackedSiteWideRoute
