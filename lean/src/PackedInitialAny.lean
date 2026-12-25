import PackedInitialCarrier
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
open HyperbolicBugma.StartSiteFacts HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedGoalSteps HyperbolicBugma.CenteredBalls
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
attribute [local irreducible] packedAtlas lockFamily

theorem local_start_any : ∀ d:Fin 4, frameValid (nextFrame origin d.val) ∧ frameValid origin ∧
    (nextFrame origin d.val).c0∈ball3.map Frame.c0 ∧ origin.c0∈ball3.map Frame.c0 ∧
    (nextFrame origin d.val).c0≠origin.c0 ∧ (nextFrame (nextFrame origin d.val) ((d.val+2)%4)).c0=origin.c0 := by
  unfold frameValid; native_decide

theorem start_indices_any {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) (d:Fin 4) :
    let p:=socketSite B .start
    let fs:=packedAtlas G hI B
    let T:=macroFrame p.1 (S.row p.2)
    ∃ hero heart h ah:Nat,
      (fromFrames fs).index.get? (shift T (nextFrame origin d.val).c0)=some hero ∧
      (fromFrames fs).index.get? (shift T origin.c0)=some heart ∧
      hero≠heart ∧ step (fullG fs) hero h=some (heart,ah) := by
  dsimp only
  let p:=socketSite B .start
  let fs:=packedAtlas G hI B
  let T:=macroFrame p.1 (S.row p.2)
  have hp:=start_site_mem hI B
  have hr:=start_site_plain hI B
  have hi:(1:Fin 4)∈activeSides hI B p:=by rw [start_active_exact hI B];simp
  have hF:=macro_valid p.1 (S.row p.2)
  have hm1:shift T (nextFrame origin d.val).c0∈fs.toList.map Frame.c0:=goal_ball_present G hI B hp hr hi (local_start_any d).2.2.1
  have hm2:shift T origin.c0∈fs.toList.map Frame.c0:=goal_ball_present G hI B hp hr hi (local_start_any d).2.2.2.1
  obtain ⟨a,ha⟩:=center_index_exists hm1
  obtain ⟨b,hb⟩:=center_index_exists hm2
  have hab:a≠b:=by
    intro he
    subst b
    have H1:fs[a]!.c0=shift T (nextFrame origin d.val).c0:=(indexed_center ha).2.1
    have H2:fs[a]!.c0=shift T origin.c0:=(indexed_center hb).2.1
    exact (local_start_any d).2.2.2.2.1 (shift_inj_frame T hF.1 (H1.symm.trans H2))
  have hTF:frameValid (compose T (nextFrame origin d.val)):=by
    exact compose_valid hF (local_start_any d).1
  have hnext:(nextFrame (compose T (nextFrame origin d.val)) ((d.val+2)%4)).c0=shift T origin.c0:=by
    rw [nextFrame_shift]
    change shift T (nextFrame (nextFrame origin d.val) ((d.val+2)%4)).c0=shift T origin.c0
    rw [(local_start_any d).2.2.2.2.2]
  have hb':(fromFrames fs).index.get? (nextFrame (compose T (nextFrame origin d.val)) ((d.val+2)%4)).c0=some b:=by rw [hnext]; exact hb
  obtain ⟨h,ah,hs⟩:=step_between hTF (d:=⟨(d.val+2)%4,by omega⟩) ha hb' (fun F H=>packed_frame_valid G hI B H)
  exact ⟨a,b,h,ah,ha,hb,hab,hs⟩


theorem start_carrier_any {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (d:Fin 4)
    {e eh v vh:Nat} {st:Nat→Stock}
    (He:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[e]!.c0)
    (Hv:BoxTube S (socketSite B .goal).1 (socketSite B .goal).2 (packedAtlas G hI B)[v]!.c0):
    let fs:=packedAtlas G hI B
    let p:=socketSite B .start
    let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities st e eh v vh
    ∃ hero heart h ah,
      fs[hero]!.c0=(chartFrame S p (nextFrame origin d.val)).c0 ∧
      fs[heart]!.c0=(chartFrame S p origin).c0 ∧
      Carrier (fullG fs) (StockBoardCore.make (fullG fs).rows.size stock hero h heart ah) hero h heart ah ∧
      stock hero=none ∧ stock heart=none:=by
  dsimp only
  let fs:=packedAtlas G hI B
  let p:=socketSite B .start
  let t:=macroFrame p.1 (S.row p.2)
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities st e eh v vh
  obtain ⟨hero,heart,h,ah,ha,hb,hd,hs⟩:=start_indices_any G hI B d
  have hi:=indexed_center ha
  have hj:=indexed_center hb
  have Hhero:fs[hero]!.c0=(chartFrame S p (nextFrame origin d.val)).c0:=hi.2.1
  have Hheart:fs[heart]!.c0=(chartFrame S p origin).c0:=hj.2.1
  have Hbox:BoxTube S p.1 p.2 fs[hero]!.c0:=by rw [Hhero];exact terminal_box p d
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
    ht.1 ht.2.1 (local_start_any d).2.1.1 (local_start_any d).2.1.2.1 hj.2.1 ((full_step fs heart ah).symm.trans hb')
  have Hb:BoxTube S p.1 p.2 fs[b]!.c0:=by rw [hc];exact terminal_box p d
  exact chart_box_stock_empty G hFar hI B Hb He Hv

end HyperbolicBugma.PackedStartPose
