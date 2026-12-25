import PackedReadyPose
import PackedSeedCorrect
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.LockedInventory HyperbolicBugma.LockedBoardReturns HyperbolicBugma.HaloTransport
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedGoalFarRay HyperbolicBugma.PackedGoalFarFinish
open HyperbolicBugma.CarrierActions HyperbolicBugma.PackedStartPose
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG

theorem endpoint_ready {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {s:State} {p h a ah:Nat}
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout
      (nodeAt G hI B) e eh v vh s (initialPhysical actualLongContract B))
    (C:Carrier (fullG (packedAtlas G hI B)) s p h a ah)
    (Hp:(packedAtlas G hI B)[p]!.c0=(chartFrame S (socketSite B .start) terminalFrame).c0) :
    ready G hFar hI B e eh v vh s .start (initialPhysical actualLongContract B).inventory:=by
  let fs:=packedAtlas G hI B
  have Hnd:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hpi:=index_at Hnd (full_step_semantics C.stepAhead).1
  rw [Hp] at hpi
  change (fromFrames fs).index.get? (shift (macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)) terminalFrame.c0)=some p at hpi
  rw [goal_ray_local.2.2.2.2.1] at hpi
  obtain ⟨_,q,k,b,bh,_,Hboard,C',Hq,Hb⟩:=Hrep
  have he:p=q:=C.player.symm.trans C'.player
  subst q
  have hh:h=k:=congrArg Entity.h (C.hero.symm.trans C'.hero)
  subst k
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (C.stepAhead.symm.trans C'.stepAhead))
  refine ⟨p,h,a,ah,?_,hpi,C',Hq,Hb⟩
  rw [Hboard]
  unfold board
  rw [packed_layout_size G hFar hI B]

theorem endpoint_finish {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh r:Nat}
    (hr:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalAttackFrame.c0)=some r)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (hes:step (fullG (packedAtlas G hI B)) e eh=some (v,vh))
    {s:State} {st:Nat→Stock}
    (H:ready G hFar hI B e eh v vh s .goal st)
    (Hc:clean actualLongContract ⟨loc B .goal,st⟩):
    ∃ t n,t.status=1∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  obtain ⟨p,h,a,ah,Hs,Hp,C,Hfree,Hfree'⟩:=make_at H
  obtain ⟨idx,head,Hi,_,Hstep,Hwide⟩:=ray_pose_family G hI B
  have hp:p=idx 16:=Option.some.inj (Hp.symm.trans (Hi 16))
  subst p
  subst s
  have Hinv:∀ i,st i∈inventory:=fun i=>HyperbolicBugma.LongLockLogic.clean_is_inventory (Hc i)
  obtain ⟨t,n,_,Hpath,Hwin⟩:=far_to_win G hFar hI B Hi Hstep (Hwide 16) Hinv hr he hv hes C ⟨Hfree,Hfree'⟩
  exact ⟨t,n,Hwin,Hpath⟩
#print axioms endpoint_ready
#print axioms endpoint_finish
end HyperbolicBugma.PackedReduction
