import PackedBlankLift
import WirePortTopology
import PackedTerminalTravelBoth
namespace HyperbolicBugma.PackedSocketTravel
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
set_option maxHeartbeats 250000
attribute [local irreducible] packedAtlas lockFamily fullG siteRole crossSiteB

theorem socket_goal_unique {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a:Socket} (ha:a.valid I)
    (he:socketSite B a=socketSite B .goal):a=.goal:=by
  have hb:(socketPort B a).block=(socketPort B .goal).block:=by
    have hh:=congrArg Prod.fst he
    change 6*(socketPort B a).block+2=6*(socketPort B .goal).block+2 at hh
    omega
  obtain ⟨_,hf⟩:=same_block_descriptor B ha (connector_valid hI Connector.goalOut).1 hb
  cases a with
  | start=>simp [slotOffset] at hf
  | goal=>rfl
  | hub p d=>simp [slotOffset] at hf;have :=p.side.isLt;omega
  | device p=>simp [slotOffset] at hf

theorem socket_no_cross {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (a:Socket):
    siteRole hI B (socketSite B a)≠.cross:=by
  intro h
  have hcross:crossSiteB hI B (socketSite B a)=true:=by
    unfold siteRole at h
    split at h
    · contradiction
    · split at h
      · assumption
      · contradiction
  have HC:=crossSiteB_sound hI B hcross
  obtain ⟨C⟩:=HC
  have hh:= (crossing_strict hI C).2.2.1
  change 3<2 at hh
  omega

theorem hub_no_lock {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Port} {d:Fin 4}
    (ha:(Socket.hub p d).valid I):siteRole hI B (socketSite B (.hub p d))≠.lock:=by
  intro h
  obtain ⟨i,hi,he⟩:=lock_site_exists hI B h
  have hb:(socketPort B (.hub p d)).block=(socketPort B (.device ⟨i,0⟩)).block:=by
    have hh:=congrArg Prod.fst he
    change 6*(socketPort B (.hub p d)).block+2=6*(socketPort B (.device ⟨i,0⟩)).block+2 at hh
    omega
  obtain ⟨_,hf⟩:=same_block_descriptor B ha (show (Socket.device ⟨i,0⟩).valid I from Or.inl hi) hb
  simp [slotOffset] at hf

theorem socket_plain {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a:Socket}
    (hn:siteRole hI B (socketSite B a)≠.lock):siteRole hI B (socketSite B a)=.plain:=by
  cases hr:siteRole hI B (socketSite B a) with
  | lock=>exact False.elim (hn hr)
  | cross=>exact False.elim (socket_no_cross hI B a hr)
  | plain=>rfl

theorem roomSide_cut : ∀ i:Fin 4,roomSide (cutSector true i)=i:=by decide

theorem socket_wire_direction {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {a:Socket} {q:Point}
    (ha:End u.val (socketPort B a)) (H:WireEdge u (socketSite B a) q):dirOf (socketSite B a) q=cutSector true (localSide a):=by
  apply roomSide_inj
  rw [roomSide_cut]
  exact room_edge_side hI B ha H

theorem ready_anchor {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a:Socket}
    (ha:a≠.start) (hb:a≠.goal) (hn:siteRole hI B (socketSite B a)≠.lock):
    readyCenter S hI B a=anchor (socketSite B a).1 (S.row (socketSite B a).2):=by
  have hh:localReady hI B a=unitK:=by
    cases a with
    | start=>contradiction
    | goal=>contradiction
    | hub=>rfl
    | device p=>change (if siteRole hI B (socketSite B (.device p))=.lock then (cutLocal true p.side).c0 else unitK)=unitK;rw [if_neg hn]
  unfold readyCenter
  rw [hh,shift_unit_center,macro_center]

end HyperbolicBugma.PackedSocketTravel
