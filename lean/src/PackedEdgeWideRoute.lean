import PackedEdgeRouteData
namespace HyperbolicBugma.PackedEdgeWideRoute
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

theorem edge_subroute {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {E:OwnedEdge B} (hE:E∈allEdges hI B)
    {a b:Vec} {xs:List Vec} (P:Route originalEdge a b xs)
    (H:∀ x∈xs,x∈linkedCells G E.src E.dst)
    {p q:Nat} (hp:(fromFrames (packedAtlas G hI B)).index.get? a=some p)
    (hq:(fromFrames (packedAtlas G hI B)).index.get? b=some q):
    WideRoute (packedAtlas G hI B) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v p q (xs.length-1) :=by
  refine @packed_route_data S G hFar I w hI B e eh v vh stocks Hw a b xs P ?_ ?_ p q hp hq
  · exact fun x hx=>edge_route_data G hI B hE (H x hx)
  · intro x hx k j hk hj
    exact @edge_goal_ball S G I w hI B E x (H x hx) k j e v hk he hv hj

end HyperbolicBugma.PackedEdgeWideRoute
