import PackedEndpointTransfer
import PackedFinalAssembly
namespace HyperbolicBugma.PackedReadyAssembly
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
open HyperbolicBugma.PackedBlankLift HyperbolicBugma.WirePortTopology HyperbolicBugma.PackedTerminalTravelBoth
open HyperbolicBugma.PackedReadyTrivial HyperbolicBugma.PackedGapVacant HyperbolicBugma.PlainSiteLabels HyperbolicBugma.PackedCutLabels
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripCrossingView HyperbolicBugma.PackedLabels HyperbolicBugma.CutArmRay
open HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.PackedSocketTravel HyperbolicBugma.PackedConnectorComposition
open HyperbolicBugma.PackedEndpointTransfer HyperbolicBugma.PackedReadyTrivial HyperbolicBugma.PackedConnectorComposition
open HyperbolicBugma.PackedBlankLift HyperbolicBugma.PackedEdgeLift HyperbolicBugma.WirePortTopology
open HyperbolicBugma.EndpointReadyReduction HyperbolicBugma.StripStockCore HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.LongLockLogic
set_option maxHeartbeats 250000
attribute [local irreducible] packedAtlas lockFamily fullG siteRole

theorem actual_ready_lifts {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (HlockSocket:∀ (stocks:Nat→Stock),(∀ i,stocks i∈inventory)→∀ p:Port,siteRole hI B (socketSite B (.device p))=.lock→
      (∀ s,ready G hFar hI B e eh v vh s (.device p) stocks→
        ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B (.device p)) (cutSector true p.side)) ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
      (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B (.device p)) (cutSector true p.side))→
        ∃ t n,ready G hFar hI B e eh v vh t (.device p) stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n))
    (Hcross:∀ (stocks:Nat→Stock),(∀ i,stocks i∈inventory)→∀ (u:PackedWire B) p q r,
      siteRole hI B p=.cross→WireEdge u p q→WireEdge u p r→∀ s,PortPose G hFar hI B e eh v vh stocks s p q→
      ∃ t n,PortPose G hFar hI B e eh v vh stocks t p r∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)
    (HlockPass:∀ {s:State} {stocks:Nat→Stock} {p:Port},ready G hFar hI B e eh v vh s (.device p) stocks→
      clean actualLongContract ⟨loc B (.device p),stocks⟩→isLock I p.block→LongLockLogic.allowed (LongLockLogic.label (stocks p.block)) p.side.val→
      ∃ t n r,r∈cleanInventory∧LongLockLogic.label r=LongLockLogic.flip (LongLockLogic.label (stocks p.block)) p.side.val∧
        ready G hFar hI B e eh v vh t (.device ⟨p.block,opposite p.side⟩) (changeStock stocks p.block r)∧
        Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):
    ReadyLifts B (fullG (packedAtlas G hI B)) (ready G hFar hI B e eh v vh):=by
  constructor
  · intro s stocks a b Hready Hclean H
    have Hw:∀ i,stocks i∈inventory:=clean_well actualLongContract Hclean
    obtain ⟨ha,hb⟩:=connector_valid hI H
    apply connector_transfer G hFar hI B H Hready
    · intro u q He Hed
      exact (endpoint_transfer G hFar hI B Hw he hv (Hgoal _ Hw) ha He Hed (HlockSocket _ Hw)).1 s Hready
    · intro u t q He Hed Ht
      exact (endpoint_transfer G hFar hI B Hw he hv (Hgoal _ Hw) hb He Hed (HlockSocket _ Hw)).2 t Ht
    · intro u t p q r H K Ht
      cases hr:siteRole hI B p with
      | lock=>
        have hd:=same_lock_side hI B hr H K
        refine ⟨t,0,?_,.nil _⟩
        unfold PortPose at Ht ⊢
        rwa [←hd]
      | cross=>exact Hcross _ Hw u p q r hr H K t Ht
      | plain=>exact plain_transit G hFar hI B Hw he hv (Hgoal _ Hw) hr H K Ht
    · intro u t p q H Ht
      exact edge_lift G hFar hI B Hw he hv (Hgoal _ Hw) H Ht
  · intro s st p u v H _ _
    exact ⟨s,0,hub_lift G hFar hI B H,.nil _⟩
  · intro s st p q H _ Hq
    exact ⟨s,0,branch_lift G hFar hI B H Hq,.nil _⟩
  · intro s st p H Hc Hl Ha
    exact HlockPass H Hc Hl Ha

end HyperbolicBugma.PackedReadyAssembly
