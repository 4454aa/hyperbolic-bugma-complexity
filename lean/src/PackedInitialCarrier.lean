import PackedPlainBox
import FullAtlasStepLaws
import NetworkBoardRep
import GoalSiteFacts
namespace HyperbolicBugma.PackedStartPose
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedLabels HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore
open HyperbolicBugma.LongLock HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.StripStockCore
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.LockedBoardReturns HyperbolicBugma.CarrierActions
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSources HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.HaloFrameAtlas
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
attribute [local irreducible] packedAtlas lockFamily

theorem start_goal_distinct {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    socketSite B .start≠socketSite B .goal:=by
  intro h
  have hx:=congrArg Prod.fst h
  change 6*(socketPort B .start).block+2=6*(socketPort B .goal).block+2 at hx
  have he:(socketPort B .start).block=(socketPort B .goal).block:=by omega
  have hbad:=goal_block_socket hI B (show Socket.start.valid I from hI.start) he
  contradiction

theorem chart_box_stock_empty {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {q e eh v vh:Nat} {st:Nat→Stock}
    (Hq:BoxTube S (socketSite B .start).1 (socketSite B .start).2 (packedAtlas G hI B)[q]!.c0)
    (He:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[e]!.c0)
    (Hv:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[v]!.c0):
    stationary (lockFamily G hFar hI B).layout Stock.entities st e eh v vh q=none:=by
  have ho:=box_no_owner G hFar hI B Hq (start_foreign hI B)
  have hd:=start_goal_distinct hI B
  have hqe:q≠e:=by intro h;subst e;exact (distinct_box_no_contact hd Hq He).1 rfl
  have hqv:q≠v:=by intro h;subst v;exact (distinct_box_no_contact hd Hq Hv).1 rfl
  simp [stationary,ho,goalStock,hqe,hqv]

theorem start_carrier {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {st:Nat→Stock}
    (He:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[e]!.c0)
    (Hv:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[v]!.c0):
    let fs:=packedAtlas G hI B
    let p:=socketSite B .start
    let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities st e eh v vh
    ∃ hero heart h ah,
      fs[hero]!.c0=(chartFrame S p startHeroFrame).c0 ∧
      fs[heart]!.c0=(chartFrame S p startHeartFrame).c0 ∧
      Carrier (fullG fs) (StockBoardCore.make (fullG fs).rows.size stock hero h heart ah) hero h heart ah ∧
      stock hero=none ∧ stock heart=none:=by
  dsimp only
  let fs:=packedAtlas G hI B
  let p:=socketSite B .start
  let t:=macroFrame p.1 (S.row p.2)
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities st e eh v vh
  obtain ⟨hero,heart,h,ah,ha,hb,hd,hs⟩:=start_indices G hI B
  have hi:=indexed_center ha
  have hj:=indexed_center hb
  have Hhero:fs[hero]!.c0=(chartFrame S p startHeroFrame).c0:=hi.2.1
  have Hheart:fs[heart]!.c0=(chartFrame S p startHeartFrame).c0:=hj.2.1
  have Hbox:BoxTube S p.1 p.2 fs[hero]!.c0:=by rw [Hhero];exact terminal_box p 1
  have Hbox':BoxTube S p.1 p.2 fs[heart]!.c0:=by rw [Hheart];exact anchor_box p
  have hv:∀ j<fs.size,frameValid fs[j]!:=by
    intro j hj;apply packed_frame_valid G hI B
    rw [getElem!_pos fs j hj];exact Array.mem_toList.mpr (Array.getElem_mem hj)
  have hnd:(fs.toList.map Frame.c0).Nodup:=by
    unfold fs;unfold packedAtlas
    exact priority_nodup (native_base_nodup S hI B)
  have hpos:hero<fs.size:=hi.1
  have laws:=full_step_laws (by omega :0<fs.size) hnd (fun j hj=>(hv j hj).1) (fun j hj=>(hv j hj).2.1)
  have sem:=full_step_semantics hs
  have hsize:(fullG fs).rows.size=fs.size:=by simp [full_rows,fromFrames]
  have hfree:stock hero=none:=chart_box_stock_empty G hFar hI B Hbox He Hv
  have hfree':stock heart=none:=chart_box_stock_empty G hFar hI B Hbox' He Hv
  refine ⟨hero,heart,h,ah,Hhero,Hheart,carrier_make laws.positive (by rw [hsize]; exact sem.1)
    (by rw [hsize];exact sem.2.2.1) hd sem.2.1 sem.2.2.2.1 hs ?_,hfree,hfree'⟩
  intro b bh hb'
  have sem' := full_step_semantics hb'
  refine ⟨by rw [hsize];exact sem'.2.2.1,straight_noBack laws hs hb',Ne.symm (laws.noLoop _ _ _ _ hb'),?_⟩
  have ht:=macro_valid p.1 (S.row p.2)
  obtain ⟨d,hc⟩:=neighbor_of_chart (fun j hj=>(hv j hj).1) (fun j hj=>(hv j hj).2.1)
    ht.1 ht.2.1 local_start.2.1.1 local_start.2.1.2.1 hj.2.1 ((full_step fs heart ah).symm.trans hb')
  have Hb:BoxTube S p.1 p.2 fs[b]!.c0:=by rw [hc];exact terminal_box p d
  exact chart_box_stock_empty G hFar hI B Hb He Hv
end HyperbolicBugma.PackedStartPose
