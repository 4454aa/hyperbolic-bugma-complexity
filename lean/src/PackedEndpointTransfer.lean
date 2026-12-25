import PackedSocketTravel
import PackedConnectorComposition
namespace HyperbolicBugma.PackedEndpointTransfer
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
set_option maxHeartbeats 200000
attribute [local irreducible] packedAtlas lockFamily fullG siteRole

theorem endpoint_transfer {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {u:PackedWire B} {a:Socket} {q:Point} (ha:a.valid I) (Hend:End u.val (socketPort B a)) (Hedge:WireEdge u (socketSite B a) q)
    (Hlock:∀ p:Port,siteRole hI B (socketSite B (.device p))=.lock→
      (∀ s,ready G hFar hI B e eh v vh s (.device p) stocks→
        ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B (.device p)) (cutSector true p.side)) ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
      (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B (.device p)) (cutSector true p.side))→
        ∃ t n,ready G hFar hI B e eh v vh t (.device p) stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)):
    (∀ s,ready G hFar hI B e eh v vh s a stocks→∃ t n,PortPose G hFar hI B e eh v vh stocks t (socketSite B a) q∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)∧
    (∀ s,PortPose G hFar hI B e eh v vh stocks s (socketSite B a) q→∃ t n,ready G hFar hI B e eh v vh t a stocks∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  have hd:=socket_wire_direction hI B Hend Hedge
  obtain ⟨hp,hdA⟩:=wire_site_active hI B Hedge
  have Hplain (ha':a≠.start) (hb':a≠.goal) (hn:siteRole hI B (socketSite B a)≠.lock):
    (∀ s,ready G hFar hI B e eh v vh s a stocks→∃ t n,PortPose G hFar hI B e eh v vh stocks t (socketSite B a) q∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)∧
    (∀ s,PortPose G hFar hI B e eh v vh stocks s (socketSite B a) q→∃ t n,ready G hFar hI B e eh v vh t a stocks∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
    have hng:socketSite B a≠socketSite B .goal:=fun he=>hb' (socket_goal_unique hI B ha he)
    have hr:=socket_plain hI B hn
    unfold ready PortPose
    rw [ready_anchor hI B ha' hb' hn]
    exact blank_bidir G hFar hI B Hw he hv Hgoal hp hr hng hdA
  cases a with
  | start=>
    unfold PortPose
    rw [hd]
    exact start_socket_bidir G hFar hI B Hw Hgoal he hv
  | goal=>
    unfold PortPose
    rw [hd]
    exact goal_socket_bidir G hFar hI B Hw Hgoal he hv
  | hub p d=>exact Hplain (by intro h;cases h) (by intro h;cases h) (hub_no_lock hI B ha)
  | device p=>
    by_cases hr:siteRole hI B (socketSite B (.device p))=.lock
    · unfold PortPose
      rw [hd]
      exact Hlock p hr
    · exact Hplain (by intro h;cases h) (by intro h;cases h) hr

end HyperbolicBugma.PackedEndpointTransfer
