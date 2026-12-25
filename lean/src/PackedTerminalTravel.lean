import PackedReadyPose
import PackedSiteRouteGap
import PackedGoalSpokeLabel
import PackedGoalFarGap
import PackedInitialCarrier
import FermiRayRoutes
import FermiGridSides
namespace HyperbolicBugma.PackedTerminalTravel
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

def rayWorld (S:GridScale) (p:Point) (n:Nat):Vec:=
  shift (macroFrame p.1 (S.row p.2)) (shift (cardFrame 1) (eastCenter n))

def rayTailList (S:GridScale) (p:Point) (m:Nat):List Vec:=
  ((steps eastCenter (S.V-m) m).map (shift (cardFrame 1))).map (shift (macroFrame p.1 (S.row p.2)))

theorem rayTail_route (S:GridScale) (p:Point) {m:Nat} (hm:m≤S.V):
    Route originalEdge (rayWorld S p m) (rayWorld S p S.V) (rayTailList S p m) := by
  have hc:=card_frame_valid 1
  have ht:=macro_valid p.1 (S.row p.2)
  exact transport_route _ ht.1 ht.2.2 (transport_route _ hc.1 hc.2.2 (east_ray_interval hm))

theorem rayTail_members {S:GridScale} {p:Point} {m:Nat} (hm:m≤S.V)
    {x:Vec} (hx:x∈rayTailList S p m):
    ∃ k,m≤k∧k≤S.V∧x=rayWorld S p k:=by
  unfold rayTailList at hx
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hu
  obtain ⟨k,hk,hk',rfl⟩:=steps_member eastCenter (S.V-m) m hz
  exact ⟨k,hk,by omega,rfl⟩

theorem world_spoke_member {S:GridScale} (G:GridFamily S) (p:Point) {k:Nat} (hk:k≤S.V):
    rayWorld S p k∈(emptySpoke (G.horiz p.2) 1).map (shift (macroFrame p.1 (S.row p.2))) :=by
  apply List.mem_map.mpr
  refine ⟨shift (cardFrame 1) (eastCenter k),?_,rfl⟩
  unfold emptySpoke
  refine List.mem_map.mpr ⟨eastCenter k,?_,rfl⟩
  apply steps_contains _ (by omega)
  change k≤0+S.V
  omega

theorem socket1_world {S:GridScale} (G:GridFamily S) (p:Point):
    socketCell G p 1=rayWorld S p S.V:=rfl

theorem start_ready_world {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    readyCenter S hI B .start=rayWorld S (socketSite B .start) 1:=by
  unfold readyCenter localReady rayWorld
  have h:(nextFrame origin 2).c0=shift (cardFrame 1) (eastCenter 1):=by native_decide
  rw [h]

theorem goal_ready_world {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    readyCenter S hI B .goal=rayWorld S (socketSite B .goal) 16:=by
  unfold readyCenter localReady rayWorld
  have h:(rayFrame 16).c0=shift (cardFrame 1) (eastCenter 16):=(ray_local_checked (16:Fin 18)).1
  rw [h]

theorem lift_center_route {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (hInv:∀ i,stocks i∈inventory)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {u z:Vec} {xs:List Vec} (P:Route originalEdge u z xs)
    (H:∀ x∈xs,(∃ p<(packedAtlas G hI B).size,(packedAtlas G hI B)[p]!.c0=x∧WideAt (packedAtlas G hI B) p)∧
      (∃ n,(x,n)∈labelRecords G hI B))
    (Hgap:∀ x∈xs,∀ p j,(fromFrames (packedAtlas G hI B)).index.get? x=some p→
      InBall (packedAtlas G hI B) p j→j≠e∧j≠v)
    {s:State} (Hstart:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s u):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t z ∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  let fs:=packedAtlas G hI B
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
  obtain ⟨p,h,a,ah,Hs,Hp,C,Hfree,Hfree'⟩:=make_at Hstart
  obtain ⟨q,Hq,Hwide⟩:=indexed_wide_point G hI B (H z (endpoint_mem P)).1
  have Hroute:=packed_route_data (eh:=eh) (vh:=vh) G hFar hI B hInv P H Hgap Hp Hq
  have Hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have Hv:∀ j<fs.size,frameValid fs[j]!:=fun j hj=>packed_frame_valid G hI B (by rw [getElem!_pos fs j hj];exact Array.mem_toList.mpr (Array.getElem_mem hj))
  have Hpos:0<fs.size:=by have hp:=Hwide.1;change q<fs.size at hp;omega
  have Hg:=fun j hj=>(Hv j hj).1
  have Hd:=fun j hj=>(Hv j hj).2.1
  have L:=full_step_laws Hpos Hn Hg Hd
  subst s
  obtain ⟨nh,b,bh,P',C',Hb,Hb'⟩:=wide_route_lift Hn Hg Hd L (stationary_well _ _ _ _ _ _ _) Hgoal Hroute C ⟨Hfree,Hfree'⟩
  exact ⟨_,_,⟨q,nh,b,bh,rfl,Hq,C',Hb,Hb'⟩,P'⟩

theorem terminal_route_data {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.plain)
    (hi:(1:Fin 4)∈activeSides hI B p) {m:Nat} (hm:m≤S.V) {x:Vec} (hx:x∈rayTailList S p m):
    (∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q)∧
    (∃ n,(x,n)∈labelRecords G hI B):=by
  obtain ⟨k,_,hk,rfl⟩:=rayTail_members hm hx
  exact blank_route_data G hI B hp hr hi (world_spoke_member G p hk)

theorem start_ray_gap {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e v:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {x:Vec} (hx:x∈rayTailList S (socketSite B .start) 1) {p j:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? x=some p)
    (H:InBall (packedAtlas G hI B) p j):j≠e∧j≠v:=by
  have hm:1≤S.V:=by have :=rayIndex_large S;omega
  obtain ⟨k,_,hk,rfl⟩:=rayTail_members hm hx
  obtain ⟨u,hu,heq⟩:=List.mem_map.mp (world_spoke_member G (socketSite B .start) hk)
  rw [←heq] at hp
  exact site_box_goal_ball G hI B (start_goal_distinct hI B)
    (blank_center_box G hI B (start_active hI B) hu) hp he hv H

theorem goal_ray_gap {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e v:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {x:Vec} (hx:x∈rayTailList S (socketSite B .goal) 16) {p j:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? x=some p)
    (H:InBall (packedAtlas G hI B) p j):j≠e∧j≠v:=by
  have hm:16≤S.V:=by have :=rayIndex_large S;omega
  obtain ⟨k,hk,_,rfl⟩:=rayTail_members hm hx
  exact goal_spoke_ball G hI B hk hp he hv H

end HyperbolicBugma.PackedTerminalTravel
