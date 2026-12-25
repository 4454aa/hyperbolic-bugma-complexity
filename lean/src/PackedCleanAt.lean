import PackedCutReadyBridge
import PackedCleanModules
import PackedModuleSizeLower
import PackedGoalStock
namespace HyperbolicBugma.PackedCleanAt
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins
open HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedCutLookup
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedLabels HyperbolicBugma.StripStockCore
open HyperbolicBugma.StripCrossingView HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.GlobalNoError HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.LockedInventory HyperbolicBugma.RegionalSnapshot HyperbolicBugma.StockBoardCore
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.LocalGeometry HyperbolicBugma.LongCutCleanPosition
open HyperbolicBugma.CrossCutCleanActual HyperbolicBugma.PackedGoalNativeGap HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FreeChartBoard HyperbolicBugma.ModuleCutMap
open HyperbolicBugma.PackedNoncutNoTags HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedGoalPlacement HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma.LongLockLogic
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedCutReadyBridge HyperbolicBugma.PackedCleanModules
open HyperbolicBugma.PackedModuleSizeLower HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedGoalLocal
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily lockFrames crossFrames longGeometry crossingGeometry cutPoses normalCutPoses fullG

theorem lock_at_clean {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {s:State} {p:Port} (hp:isLock I p.block)
    (H:ready G hFar hI B e eh v vh s (.device p) stocks)
    (Hhead:s.cells[s.player]!.h=(cutPoses[p.side.val]!).2)
    (hc:stocks p.block∈cleanInventory) (ha:LongLockLogic.allowed (LongLockLogic.label (stocks p.block)) p.side.val):
    ∃ T n r,r∈cleanInventory∧LongLockLogic.label r=LongLockLogic.flip (LongLockLogic.label (stocks p.block)) p.side.val∧
      ready G hFar hI B e eh v vh T (.device ⟨p.block,opposite p.side⟩) (changeStock stocks p.block r)∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s T n:=by
  have hs:=lockSite_mem hI B hp
  have hr:=lockSite_role hI B hp
  have Hc:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame (lockSite B p.block).1 (S.row (lockSite B p.block).2)) (cutLocal true p.side).c0):=by
    unfold ready readyCenter localReady at H
    simp only [show socketSite B (.device p)=lockSite B p.block from rfl,hr,if_true] at H
    exact H
  have Hlabel:=lock_side_label hI B hp p.side
  obtain ⟨Hrep,Hplayer⟩:=center_cut_rep G hFar hI B hs (lock:=true) hr Hlabel Hw Hc
  have hh:=lock_module_size G hI B hs hr
  have HE:=goal_index_no_owner G hFar hI B goalSmall.1 he
  have HV:=goal_index_no_owner G hFar hI B goalSmall.2.1 hv
  obtain ⟨T,n,r,Hp,Hr,Hl,HT,HTp⟩:=packed_lock_clean G hFar hI B (port:=p) hh Hgoal HE HV Hrep rfl hp Hplayer Hhead hc ha
  have HTc:=rep_center_cut G hFar hI B hs (lock:=true) hr (i:=opposite p.side) HT HTp
  refine ⟨T,n,r,Hr,Hl,?_,Hp⟩
  unfold ready readyCenter localReady
  simp only [device_site_same,hr,if_true]
  exact HTc

theorem cross_at_clean {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ j,stocks j∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    {s:State} {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.cross) (i:Fin 4)
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame p.1 (S.row p.2)) (cutLocal false i).c0))
    (Hhead:s.cells[s.player]!.h=(normalCutPoses[i.val]!).2):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (shift (macroFrame p.1 (S.row p.2)) (cutLocal false (opposite i)).c0) ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  have Hlabel:=cross_side_label hI B hr i
  obtain ⟨Hrep,Hplayer⟩:=center_cut_rep G hFar hI B hp (lock:=false) hr Hlabel Hw H
  have Hplayer' : s.player=ProtectedEmbed.slot (queryChart S p) crossFrames (packedAtlas G hI B) (normalCutPoses[i.val]!).1:=Hplayer
  have Hrep' : NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s ⟨channelNode p i,stocks⟩:=Hrep
  obtain ⟨t,n,Hpath,Ht,Htp⟩:=packed_cross_clean G hFar hI B hp hr (cross_module_size G hI B hp hr) Hgoal he hv Hrep' rfl Hplayer' Hhead
  have Htp':t.player=ProtectedEmbed.slot (queryChart S p) (sourceFrames false) (packedAtlas G hI B) (nativePoses false)[(opposite i).val]!.1:=Htp
  have Hc:=rep_center_cut G hFar hI B hp (lock:=false) hr (i:=opposite i) Ht Htp'
  exact ⟨t,n,Hc,Hpath⟩

end HyperbolicBugma.PackedCleanAt
