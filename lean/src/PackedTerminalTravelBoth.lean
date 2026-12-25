import PackedTerminalTravel
namespace HyperbolicBugma.PackedTerminalTravelBoth
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.PackedWideAt HyperbolicBugma.PackedOpenCover HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.PackedLabels
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ActualIndexedWideRoute HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.LockedInventory HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.TaggedVacant HyperbolicBugma.PriorityAtlas HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.MetricDiscretization HyperbolicBugma.LongLock
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.LorentzCone HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.SampleMargins HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedWideRouteCenters HyperbolicBugma.PackedSiteRouteGap
open HyperbolicBugma.PackedGoalFarRay HyperbolicBugma.PackedGoalFarGap HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.ActualArmTransport
open HyperbolicBugma.FermiGridSides HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedStartPose HyperbolicBugma.StartSiteFacts HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.CarrierActions HyperbolicBugma.GramInverse
open HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FermiHalfspaceRoute HyperbolicBugma.CutArmRay
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
attribute [local irreducible] packedAtlas lockFamily socketSite siteRole


open HyperbolicBugma.PackedTerminalTravel

theorem start_socket_bidir {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (hInv:∀ i,stocks i∈inventory)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    (∀ s,ready G hFar hI B e eh v vh s .start stocks→
      ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B .start) 1)∧
        Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
    (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B .start) 1)→
      ∃ t n,ready G hFar hI B e eh v vh t .start stocks∧
        Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  let P:=socketSite B Socket.start
  have hm:1≤S.V:=by have :=rayIndex_large S;omega
  have RP:=rayTail_route S P hm
  have Hdata:∀ x∈rayTailList S P 1,(∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q) ∧
      (∃ n,(x,n)∈labelRecords G hI B):=
    fun _ hx=>terminal_route_data G hI B (start_site_mem hI B) (start_site_plain hI B) (start_active hI B) hm hx
  have Hgap:∀ x∈rayTailList S P 1,∀ p j,(fromFrames (packedAtlas G hI B)).index.get? x=some p→
    InBall (packedAtlas G hI B) p j→j≠e∧j≠v:=
    fun _ hx _ _ hp H=>start_ray_gap G hI B he hv hx hp H
  constructor
  · intro s H
    unfold ready at H
    rw [start_ready_world] at H
    obtain ⟨t,n,Ht,P'⟩:=lift_center_route G hFar hI B hInv Hgoal RP Hdata Hgap H
    exact ⟨t,n,by rw [socket1_world];exact Ht,P'⟩
  · intro s H
    rw [socket1_world] at H
    obtain ⟨t,n,Ht,P'⟩:=lift_center_route G hFar hI B hInv Hgoal (reverse_route_exact RP)
      (fun x hx=>Hdata x (List.mem_reverse.mp hx))
      (fun x hx=>Hgap x (List.mem_reverse.mp hx)) H
    exact ⟨t,n,by unfold ready;rw [start_ready_world];exact Ht,P'⟩

theorem goal_socket_bidir {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (hInv:∀ i,stocks i∈inventory)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    (∀ s,ready G hFar hI B e eh v vh s .goal stocks→
      ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B .goal) 1)∧
        Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
    (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B .goal) 1)→
      ∃ t n,ready G hFar hI B e eh v vh t .goal stocks∧
        Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  let P:=socketSite B Socket.goal
  have hm:16≤S.V:=by have :=rayIndex_large S;omega
  have RP:=rayTail_route S P hm
  have Hdata:∀ x∈rayTailList S P 16,(∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q) ∧
      (∃ n,(x,n)∈labelRecords G hI B):=
    fun _ hx=>terminal_route_data G hI B (goal_site_mem hI B) (goal_site_plain hI B) (goal_active hI B) hm hx
  have Hgap:∀ x∈rayTailList S P 16,∀ p j,(fromFrames (packedAtlas G hI B)).index.get? x=some p→
    InBall (packedAtlas G hI B) p j→j≠e∧j≠v:=
    fun _ hx _ _ hp H=>goal_ray_gap G hI B he hv hx hp H
  constructor
  · intro s H
    unfold ready at H
    rw [goal_ready_world] at H
    obtain ⟨t,n,Ht,P'⟩:=lift_center_route G hFar hI B hInv Hgoal RP Hdata Hgap H
    exact ⟨t,n,by rw [socket1_world];exact Ht,P'⟩
  · intro s H
    rw [socket1_world] at H
    obtain ⟨t,n,Ht,P'⟩:=lift_center_route G hFar hI B hInv Hgoal (reverse_route_exact RP)
      (fun x hx=>Hdata x (List.mem_reverse.mp hx))
      (fun x hx=>Hgap x (List.mem_reverse.mp hx)) H
    exact ⟨t,n,by unfold ready;rw [goal_ready_world];exact Ht,P'⟩

end HyperbolicBugma.PackedTerminalTravelBoth
