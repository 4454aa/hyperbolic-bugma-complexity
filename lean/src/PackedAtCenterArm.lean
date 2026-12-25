import PackedAtCenterEnter
namespace HyperbolicBugma.PackedAtCenterArm
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripStockCore
open HyperbolicBugma.LongLock HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.SampleMargins HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.FermiGridSides
open HyperbolicBugma.LockedInventory HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas HyperbolicBugma.GramInverse
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.CarrierActions HyperbolicBugma.Segments
open HyperbolicBugma.LocalGeometry HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedAtCenterTransport
open HyperbolicBugma.PackedPrefixStraight HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedPrefixPath
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CompleteCutArms HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedSiteOrientation HyperbolicBugma.StraightCarrierLift HyperbolicBugma.StraightCarrierBackward
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.WideOrientationLift HyperbolicBugma.CarrierProjection
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.Periodic HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.PackedSiteWideRoute HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedAtCenterEnter
open HyperbolicBugma.PackedAtCenterPrefix
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

theorem arm_travel {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) {lock:Bool} (hr:siteRole hI B P=roleOf lock) (i:Fin 4)
    (hng:P≠socketSite B .goal)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory)
    (Hwell:WellStock (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh))
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {s:State} {a b:Vec} {xs:List Vec} (R:Route originalEdge a b xs)
    (Hxs:∀ x∈xs,x∈((G.device P.2 lock).arms i).map (shift (macroFrame P.1 (S.row P.2))))
    (Hs:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s a):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t b∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  have hb:b∈xs:=List.mem_reverse.mp (route_head_mem (reverse_route_exact R))
  obtain ⟨q,hq,_⟩:=indexed_wide_point G hI B (arm_route_data G hI B hP hr i (Hxs b hb)).1
  obtain ⟨t,Ht,Hp⟩:=atcenter_wide G hFar hI B Hwell Hgoal Hs hq
    (fun p hp=>arm_subroute G hFar hI B Hw he hv hP hr hng i R Hxs hp hq)
  exact ⟨t,_,Ht,Hp⟩

end HyperbolicBugma.PackedAtCenterArm
