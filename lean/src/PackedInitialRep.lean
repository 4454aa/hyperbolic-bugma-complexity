import PackedInitialCarrier
import PackedTerminalLabelFullFast
namespace HyperbolicBugma.PackedStartPose
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Game
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedLabels
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.FermiStrip
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.StripStockCore
open HyperbolicBugma.LongLock HyperbolicBugma.LongLockLogic HyperbolicBugma.StockBoardCore
open HyperbolicBugma.LockedBoardReturns HyperbolicBugma.LockedInventory HyperbolicBugma.CarrierActions
open HyperbolicBugma.AtlasRegionRecords HyperbolicBugma.StartSiteFacts HyperbolicBugma.CutArmRay
open HyperbolicBugma.PackedTerminalLabelFullFast
open HyperbolicBugma.FermiGridSources
set_option maxHeartbeats 100000
set_option maxRecDepth 5000
attribute [local irreducible] packedAtlas lockFamily

theorem packed_layout_size {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    (lockFamily G hFar hI B).layout.size=(fullG (packedAtlas G hI B)).rows.size:=by
  rw [full_rows,atlas_row_size]
  unfold lockFamily RegionFamily.layout
  rfl

theorem start_rep {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat}
    (He:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[e]!.c0)
    (Hv:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[v]!.c0):
    ∃ init, Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B)
      e eh v vh init (initialPhysical actualLongContract B) ∧
      ∃ hero heart h ah, (packedAtlas G hI B)[hero]!.c0=(chartFrame S (socketSite B .start) startHeroFrame).c0 ∧
        (packedAtlas G hI B)[heart]!.c0=(chartFrame S (socketSite B .start) startHeartFrame).c0 ∧
        Carrier (fullG (packedAtlas G hI B)) init hero h heart ah := by
  let c:=initialPhysical actualLongContract B
  obtain ⟨p,a,h,ah,Hp,Ha,HC,hp,ha⟩:=start_carrier G hFar hI B (st:=c.inventory) He Hv
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities c.inventory e eh v vh
  let init:=StockBoardCore.make (fullG (packedAtlas G hI B)).rows.size stock p h a ah
  have HC':Carrier (fullG (packedAtlas G hI B)) init p h a ah:=HC
  have hP:p<(packedAtlas G hI B).size:=(full_step_semantics HC'.stepAhead).1
  have hn:nodeAt G hI B p h=some c.pos:=by
    change nodeAt G hI B p h=some (loc B .start)
    apply terminal_nodeAt G hI B (show Socket.start.valid I from hI.start)
      (start_site_mem hI B) (start_site_plain hI B) hP
    exact Hp
  have hB:init=board (lockFamily G hFar hI B).layout Stock.entities c.inventory e eh v vh p h a ah:=by
    unfold init board
    rw [packed_layout_size G hFar hI B]
  refine ⟨init,⟨?_,p,h,a,ah,hn,hB,HC',hp,ha⟩,p,a,h,ah,Hp,Ha,HC'⟩
  intro i
  exact clean_is_inventory (initial_clean actualLongContract hI B i)
#print axioms start_rep
end HyperbolicBugma.PackedStartPose
