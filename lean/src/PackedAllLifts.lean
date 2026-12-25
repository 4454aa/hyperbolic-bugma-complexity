import PackedNativePass
import PackedNativeAxis
import PackedLockSocketActual
import PackedFinalAssembly
namespace HyperbolicBugma.PackedAllLifts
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
open HyperbolicBugma.CutArmRay
open HyperbolicBugma.PackedAtCenterArm
open HyperbolicBugma.PackedCutSocketTravel HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.PackedGapEndpoints HyperbolicBugma.PackedLabels HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedNativeTravel HyperbolicBugma.PackedNativeHeading HyperbolicBugma.PackedCleanAt
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedWireComposition HyperbolicBugma.WirePortTopology HyperbolicBugma.CrossPortTopology
open HyperbolicBugma.PackedBlankLift HyperbolicBugma.PackedReadyAssembly HyperbolicBugma.StripStockCore HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.LongLockLogic HyperbolicBugma.PackedCutLabels HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.PackedNativePass HyperbolicBugma.PackedNativeAxis HyperbolicBugma.PackedReduction
set_option maxHeartbeats 200000
attribute [local irreducible] packedAtlas fullG lockFamily

theorem actual_lifts_required {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):LiftsRequired G hFar hI B:=by
  intro e eh v vh he hv Hstep Hgoal
  have Haxis:AxisContract G hFar hI B:=by
    intro p lock hp hr i e eh v vh stocks s H
    exact actual_native_axis G hFar hI B hp hr i H
  apply actual_ready_lifts G hFar hI B he hv Hgoal
  · intro stocks Hw p hr
    exact lock_socket_actual G hFar hI B Hw he hv (Hgoal _ Hw) p hr
  · intro stocks Hw u p q r hr H K s Hpose
    exact crossing_transit G hFar hI B Haxis Hw he hv (Hgoal _ Hw) hr H K Hpose
  · intro s stocks p H Hc Hp Ha
    exact lock_pass G hFar hI B Haxis he hv Hgoal H Hc Hp Ha

#print axioms actual_lifts_required
end HyperbolicBugma.PackedAllLifts
