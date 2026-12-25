import PackedNativeHeading
import CrossPortTopology
import PackedReadyAssembly
namespace HyperbolicBugma.PackedNativePass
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
set_option maxHeartbeats 300000
attribute [local irreducible] packedAtlas lockFamily fullG lockFrames crossFrames cutPoses normalCutPoses

/-- All actual native cut poses admit their two axial headings. -/
def AxisContract {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) : Prop:=
  ∀ p lock (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) e eh v vh (stocks:Nat→Stock) (s:State),
    NativeAt G hFar hI B e eh v vh stocks p lock i s→NativeAxis G hI B p lock i s

theorem crossing_transit {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (Haxis:AxisContract G hFar hI B)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {u:PackedWire B} {p q r:Point} (hr:siteRole hI B p=.cross) (H:WireEdge u p q) (K:WireEdge u p r) {s:State}
    (Hpose:PortPose G hFar hI B e eh v vh stocks s p q):
    ∃ t n,PortPose G hFar hI B e eh v vh stocks t p r∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  by_cases h:dirOf p q=dirOf p r
  · refine ⟨s,0,?_,.nil _⟩
    unfold PortPose at Hpose ⊢
    rwa [←h]
  · have hp: p∈sites hI B:=(wire_site_active hI B H).1
    obtain ⟨i,hi,hj⟩:=cross_side_pair (dirOf p q) (dirOf p r) (wire_cross_one_channel hI B hr H K) h
    unfold PortPose at Hpose
    rw [←hi] at Hpose
    obtain ⟨x,n,Hx,Hhead,Hpath⟩:=native_enter G hFar hI B hp (lock:=false) hr i Hw Hgoal he hv Hpose (actual_native_heading G hFar hI B hp (lock:=false) hr i)
    obtain ⟨y,m,Hy,Hpath'⟩:=cross_at_clean G hFar hI B Hw he hv Hgoal hp hr i Hx Hhead
    obtain ⟨t,k,Ht,Hpath''⟩:=native_exit G hFar hI B hp (lock:=false) hr (opposite i) Hw Hgoal he hv Hy (Haxis p false hp hr (opposite i) e eh v vh stocks y Hy)
    refine ⟨t,n+m+k,?_,path_append (path_append Hpath Hpath') Hpath''⟩
    unfold PortPose
    rwa [←hj]

theorem lock_pass {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (Haxis:AxisContract G hFar hI B)
    {e eh v vh:Nat} {stocks:Nat→Stock}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:∀ stocks,(∀ j,stocks j∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {s:State} {p:Port} (H:ready G hFar hI B e eh v vh s (.device p) stocks)
    (Hclean:clean actualLongContract ⟨loc B (.device p),stocks⟩) (hp:isLock I p.block)
    (ha:LongLockLogic.allowed (LongLockLogic.label (stocks p.block)) p.side.val):
    ∃ t n r,r∈cleanInventory∧LongLockLogic.label r=LongLockLogic.flip (LongLockLogic.label (stocks p.block)) p.side.val∧
      ready G hFar hI B e eh v vh t (.device ⟨p.block,opposite p.side⟩) (changeStock stocks p.block r)∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  let P:=lockSite B p.block
  have hs:P∈sites hI B:=lockSite_mem hI B hp
  have hr:siteRole hI B P=.lock:=lockSite_role hI B hp
  have Hw:∀ i,stocks i∈inventory:=clean_well actualLongContract Hclean
  have Hc:NativeAt G hFar hI B e eh v vh stocks P true p.side s:=by
    unfold ready readyCenter localReady at H
    simp only [show socketSite B (.device p)=P from rfl,hr,if_true] at H
    exact H
  obtain ⟨x,n,Hx,Hpath⟩:=native_exit G hFar hI B hs (lock:=true) hr p.side Hw (Hgoal _ Hw) he hv Hc (Haxis P true hs hr p.side e eh v vh stocks s Hc)
  obtain ⟨y,m,Hy,Hhead,Hpath'⟩:=native_enter G hFar hI B hs (lock:=true) hr p.side Hw (Hgoal _ Hw) he hv Hx (actual_native_heading G hFar hI B hs (lock:=true) hr p.side)
  have Hy':ready G hFar hI B e eh v vh y (.device p) stocks:=by
    unfold ready readyCenter localReady
    simp only [show socketSite B (.device p)=P from rfl,hr,if_true]
    exact Hy
  obtain ⟨t,k,r,Hr,Hl,Ht,Hpath''⟩:=lock_at_clean G hFar hI B Hw he hv (Hgoal _ Hw) hp Hy' Hhead (Hclean p.block) ha
  exact ⟨t,n+m+k,r,Hr,Hl,Ht,path_append (path_append Hpath Hpath') Hpath''⟩

end HyperbolicBugma.PackedNativePass
