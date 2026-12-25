import PackedAtCenterArm
namespace HyperbolicBugma.PackedCutSocketTravel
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
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

open HyperbolicBugma.PackedAtCenterArm
theorem cut_to_socket {S:GridScale} (G:GridFamily S)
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
    {s:State}
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0))
    (Haxis:∀ p h:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock i 16)) k→
      s.cells[s.player]!.h=h→h=k.val∨h=(k.val+2)%4):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (socketCell G P (cutSector lock i))∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨r,n,Hr,Hpath⟩:=prefix_exit G hFar hI B hP hr i Hw Hwell Hgoal he hv H Haxis
  obtain ⟨t,m,Ht,Hpath'⟩:=arm_travel G hFar hI B hP hr i hng Hw Hwell Hgoal he hv
      (device_grid_route G P.1 P.2 lock i) (fun _ h=>h) Hr
  exact ⟨t,n+m,Ht,path_append Hpath Hpath'⟩

theorem socket_to_cut {S:GridScale} (G:GridFamily S)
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
    {s:State}
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (socketCell G P (cutSector lock i))):
    ∃ t n p,∃ k:Fin 4,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n ∧
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)=some p∧
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock i 16)) k ∧
      t.cells[t.player]!.h=(k.val+2)%4:=by
  obtain ⟨r,n,Hr,Hpath⟩:=arm_travel G hFar hI B hP hr i hng Hw Hwell Hgoal he hv
      (reverse_route_exact (device_grid_route G P.1 P.2 lock i)) (fun _ h=>List.mem_reverse.mp h) H
  obtain ⟨t,m,p,k,Ht,Hpath',Hidx,Hpose,Hhead⟩:=prefix_enter G hFar hI B hP hr i hng Hw Hwell Hgoal he hv Hr
  exact ⟨t,n+m,p,k,Ht,path_append Hpath Hpath',Hidx,Hpose,Hhead⟩

end HyperbolicBugma.PackedCutSocketTravel
