import PackedCutExact
import PackedRegionVacancy
import LongCutCleanPosition
import CrossCutCleanActual
import PackedGoalNativeGap
namespace HyperbolicBugma.PackedCleanModules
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
set_option maxHeartbeats 500000
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma.LongLockLogic
attribute [local irreducible] packedAtlas lockFrames crossFrames lockR19 crossR19 longGeometry crossingGeometry cutPoses normalCutPoses

theorem packed_lock_clean {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {s:State} {c:Config Stock} {port:Port}
    (Hn:longGeometry.rows.size≤(fullG (packedAtlas G hI B)).rows.size)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities c.inventory e eh v vh) e eh v vh)
    (HE:(lockFamily G hFar hI B).layout.owner e=none) (HV:(lockFamily G hFar hI B).layout.owner v=none)
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hpos:c.pos=loc B (.device port)) (Hlock:isLock I port.block)
    (Hplayer:s.player=lockAddress G hI B port.block (cutPoses[port.side.val]!).1)
    (Hheading:s.cells[s.player]!.h=(cutPoses[port.side.val]!).2)
    (Hclean:c.inventory port.block∈cleanInventory)
    (Hallowed:LongLockLogic.allowed (LongLockLogic.label (c.inventory port.block)) port.side.val):
    ∃ T n r,Segments.Path (RawAction (fullG (packedAtlas G hI B))) s T n∧r∈cleanInventory∧
      LongLockLogic.label r=LongLockLogic.flip (LongLockLogic.label (c.inventory port.block)) port.side.val∧
      NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh T
        ⟨loc B (.device ⟨port.block,opposite port.side⟩),changeStock c.inventory port.block r⟩ ∧
      T.player=lockAddress G hI B port.block (cutPoses[(opposite port.side).val]!).1:=by
  let fs:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  have Hsize:L.size=(fullG fs).rows.size:=by change fs.size=(fullG fs).rows.size;rw [full_rows,atlas_row_size]
  have Hgeom:=lock_embed G hFar hI B Hlock
  have Hreg:∀ q,L.localRegion port.block q=lockR19 q:=by
    intro q
    obtain ⟨a,ha⟩:=Hlock
    change lockRegion I port.block q=lockR19 q
    simp [lockRegion,ha]
  have Haddress:L.address port.block=ProtectedEmbed.slot (queryChart S (lockSite B port.block)) lockFrames fs:=rfl
  have hp:=lockSite_mem hI B Hlock
  have hr:=lockSite_role hI B Hlock
  have Hside (j:Fin 4):sideLabel hI B (lockSite B port.block) (cutSector true j)=some (loc B (.device ⟨port.block,j⟩)):=
    lock_side_label hI B Hlock j
  have Hlabel (j:Fin 4):∃ z,sideLabel hI B (lockSite B port.block) (cutSector true (if true then j else portOrder false j))=some z:=
    ⟨_,Hside j⟩
  have Hcut:∀ st q,lockR19 q=true→st.player=ProtectedEmbed.slot (queryChart S (lockSite B port.block)) lockFrames fs q→
      cut (nodeAt G hI B) st=chartCut cutPoses (ProtectedEmbed.slot (queryChart S (lockSite B port.block)) lockFrames fs) st:=by
    intro st q hq hs
    exact packed_cut_exact G hFar hI B hp (lock:=true) hr Hlabel st q hq hs
  have Hnode:∀ j:Fin 4,∀ h<4,
      nodeAt G hI B (ProtectedEmbed.slot (queryChart S (lockSite B port.block)) lockFrames fs (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩)):=by
    intro j h hh
    exact mapped_cut_label G hFar hI B hp (lock:=true) hr (Hside j) h
  exact long_cut_clean_position B rfl Hsize Hgeom Hn Hreg Haddress Hgoal HE HV Hcut Hrep Hplayer Hheading Hnode Hclean Hallowed

theorem packed_cross_clean {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {s:State} {c:Config Stock} {p:Point} {i:Fin 4}
    (hp:p∈sites hI B) (hr:siteRole hI B p=.cross)
    (Hn:crossingGeometry.rows.size≤(fullG (packedAtlas G hI B)).rows.size)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities c.inventory e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hpos:c.pos=channelNode p i)
    (Hplayer:s.player=ProtectedEmbed.slot (queryChart S p) crossFrames (packedAtlas G hI B) (normalCutPoses[i.val]!).1)
    (Hheading:s.cells[s.player]!.h=(normalCutPoses[i.val]!).2):
    ∃ T n,Segments.Path (RawAction (fullG (packedAtlas G hI B))) s T n∧
      NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh T c ∧
      T.player=ProtectedEmbed.slot (queryChart S p) crossFrames (packedAtlas G hI B) (normalCutPoses[(i.val+2)%4]!).1:=by
  let fs:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  have Hsize:L.size=(fullG fs).rows.size:=by change fs.size=(fullG fs).rows.size;rw [full_rows,atlas_row_size]
  have E:ProtectedEmbed (queryChart S p) crossFrames fs crossQ19:=packed_protected_embed G hFar hI B hp (lock:=false) hr
  have Hfree:FreeChart L crossR19 (ProtectedEmbed.slot (queryChart S p) crossFrames fs) e v:=by
    apply cross_chart_free G hFar hI B hp hr
    intro q hq
    have hF:=(query_slot_native G hFar hI B hp (lock:=false) hr (crossR19_in hq) (active_query (lock:=false) hq)).2
    have hF':fs[ProtectedEmbed.slot (queryChart S p) crossFrames fs q]!∈install S p (nativeLocal (siteRole hI B p)):=by rw [hr];exact hF
    exact native_centers_no_goal G hI B hF' rfl he hv
  have Hlabel (j:Fin 4):∃ z,sideLabel hI B p (cutSector false (if false then j else portOrder false j))=some z:=
    ⟨_,cross_side_label hI B hr j⟩
  have Hcut:∀ st q,crossR19 q=true→st.player=ProtectedEmbed.slot (queryChart S p) crossFrames fs q→
      cut (nodeAt G hI B) st=chartCut normalCutPoses (ProtectedEmbed.slot (queryChart S p) crossFrames fs) st:=by
    intro st q hq hs
    exact packed_cut_exact G hFar hI B hp (lock:=false) hr Hlabel st q hq hs
  have Hnode:∀ j:Fin 4,∀ h<4,nodeAt G hI B (ProtectedEmbed.slot (queryChart S p) crossFrames fs (normalCutPoses[j.val]!).1) h=some (channelNode p j):=by
    intro j h hh
    exact mapped_cut_label G hFar hI B hp (lock:=false) hr (cross_side_label hI B hr j) h
  exact crossing_cut_clean_lift rfl Hsize E Hn Hfree Hgoal Hcut Hrep Hpos Hplayer Hheading Hnode

#print axioms packed_lock_clean
#print axioms packed_cross_clean
end HyperbolicBugma.PackedCleanModules
