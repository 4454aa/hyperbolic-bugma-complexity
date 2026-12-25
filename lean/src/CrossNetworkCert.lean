import NetworkBoardRep
import ModuleRunBridge
import CrossActualVisitSome
namespace HyperbolicBugma.CrossNetworkCert
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry HyperbolicBugma.ReadAudit
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.ModuleEntryCarrier HyperbolicBugma.ModuleCutMap HyperbolicBugma.ModuleReturnBoard
open HyperbolicBugma.ModuleContextAssembly HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.GadgetSource
open HyperbolicBugma.StripCrossingView HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
attribute [local irreducible] crossingGeometry normalCutPoses crossR19 inventory
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem crossing_context_noWin {A ts G i rev s Root Cut}
    (ctx : ActualCrossContextSome A ts G i rev s Root Cut)
    {W : Option State} {k d : Nat} (hRun : Run G Root rev Cut W k)
    (hcu : W.any Cut=false) (hd : d<4)
    (hskip : (W.isNone && d==(if rev then 0 else 2))=false)
    {T : State} (ht : transition G (W.getD Root) d=.ok (some T)) : T.status≠1 := by
  obtain ⟨e,eh,v,vh,hsen,he,hv⟩:=ctx.sentinel
  have hcert : CertifiedActions allLocalDirections crossLocalSweeps crossR19 crossingGeometry s rev CrossingTheorems.isCut := by
    intro w k d hw hc hd hs
    exact crossShared_certified crossShared_verified ctx.port ctx.root hw hc hd hs
  have hbri : Bridge crossingGeometry G s Root rev CrossingTheorems.isCut Cut
      (moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root) := by
    intro w W k d hw hW hc hd hs
    exact sentinelFrameBridge_live_certified (Cut:=Cut) ctx.geom.injective ctx.relate
      (allDirectionMatchOff (cross_step_match19 ctx.geom ctx.rows)) (cross_sweep_contract19 ctx.geom ctx.sweep)
      ctx.size hcert (crossRootLive ctx.port ctx.root) hsen he hv hw hW hc hd hs
  have hL:=crossRootLive ctx.port ctx.root
  have hc : ReachCut crossingGeometry s rev CrossingTheorems.isCut Cut
      (moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root) := by
    intro w W k hw hW
    exact certifiedReachCut_some hcert hL ctx.cut hw hW
  have hstatus : ∀ s t,moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  obtain ⟨w,hlocal,hm⟩:=reflect_reachCut hc hstatus hbri hRun
  have hcl : w.any CrossingTheorems.isCut=false := (hc hlocal hm).trans hcu
  have hsk : (w.isNone && d==(if rev then 0 else 2))=false := by rw [isNone_rel hm];exact hskip
  obtain ⟨u,hu,hm'⟩:=result_right (hbri hlocal hm hcl hd hsk) ht
  have hh:=ModuleRunBridge.crossing_no_win ctx.port ctx.root hlocal hcl hd hsk hu
  rw [←hstatus u T hm']
  exact hh

/-- Local actual crossing first returns reconstruct canonical global
board and keep the channel node, for any stock contract on other locks. -/
theorem crossing_module_cert {K:LockContract Stock} {S:Instance} {w:Nat}
    (B:Bandwidth S w) {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A ts G i rev s Root Cut} {e eh v vh p h a ah : Nat} {z:Nat×Nat}
    {c:Config Stock}
    (ctx:ActualCrossContextSome A ts G i rev s Root Cut)
    (Hsize:L.size=G.rows.size)
    (C:FreeChart L crossR19 (ProtectedEmbed.slot A crossFrames ts) e v)
    (Hw:∀ t,c.inventory t∈inventory)
    (hp:crossR19 p=true) (ha:crossR19 a=true) (hh:h<4) (hah:ah<4)
    (Hroot:Root=board L Stock.entities c.inventory e eh v vh
      (ProtectedEmbed.slot A crossFrames ts p) h (ProtectedEmbed.slot A crossFrames ts a) ah)
    (hpos:c.pos=channelNode z ⟨i,ctx.port⟩)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[j.val]!).1) h=some (channelNode z j)) :
    ModuleCert K B G Cut (NetworkBoardRep.Rep G L nodeAt e eh v vh) Root c rev := by
  refine ⟨?_,?_⟩
  · intro r n d t hrun hcut hd hs htrans
    exact crossing_context_noWin ctx (ModuleRunBridge.to_run hrun) hcut hd hs htrans
  · intro T n hrun hcut
    obtain ⟨u,j,Hlocal,Hidx,Hstate,Hpar,Hlogic,Hm⟩:=actual_cross_visit_sound_some ctx (ModuleRunBridge.to_run hrun) hcut
    rw [Hroot] at Hm
    obtain ⟨b,bh,Hstep,hp',hb',Ht⟩:=crossing_return_board C hp ha hh hah Hidx Hstate Hm
    obtain ⟨hj4,_,_,_,hh4,hbh4⟩:=cross_cut_carrier Hidx Hstep
    obtain ⟨_,Hcp⟩:=generic_cut_index Hidx
    let fj:Fin 4:=⟨j,hj4⟩
    have hSame : channelNode z fj=channelNode z ⟨i,ctx.port⟩ := by
      rcases Hlogic with hl|hl
      · have he:fj=(⟨i,ctx.port⟩:Fin 4) := Fin.ext hl
        rw [he]
      · have he:fj=GadgetSource.opposite ⟨i,ctx.port⟩ := Fin.ext hl.2
        rw [he,channel_opposite]
    have Hn:=Hnode fj u.cells[u.player]!.h hh4
    change nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[j]!).1) _=some _ at Hn
    rw [Hcp,hSame,←hpos] at Hn
    have Hcarr:=crossing_entry_carrier (stocks:=c.inventory) (eh:=eh) (vh:=vh)
      Hsize C (cross_step_match19 ctx.geom ctx.rows) hj4
      (show normalCutPoses[j]! = (u.player,(normalCutPoses[j]!).2) from Prod.ext Hcp rfl) Hstep
    rw [←Ht] at Hcarr
    exact ⟨c,⟨Hw,ProtectedEmbed.slot A crossFrames ts u.player,u.cells[u.player]!.h,ProtectedEmbed.slot A crossFrames ts b,bh,Hn,Ht,Hcarr.1,Hcarr.2.1,Hcarr.2.2⟩,Reach.refl _⟩

end HyperbolicBugma.CrossNetworkCert

namespace HyperbolicBugma.CrossNetworkCert
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry HyperbolicBugma.ReadAudit
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.ModuleEntryCarrier HyperbolicBugma.ModuleCutMap HyperbolicBugma.ModuleReturnBoard
open HyperbolicBugma.ModuleContextAssembly HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.GadgetSource
open HyperbolicBugma.StripCrossingView HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
attribute [local irreducible] crossingGeometry normalCutPoses crossR19 inventory
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A genuine clean crossing traversal from its inward-facing entry
reaches its opposite physical port, preserving the original board
stock and the strip-channel label. -/
theorem crossing_clean_board {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A ts G i s Root Cut} {e eh v vh p h a ah : Nat} {z:Nat×Nat}
    {c:Config Stock}
    (ctx:ActualCrossContextSome A ts G i false s Root Cut)
    (Hsize:L.size=G.rows.size)
    (C:FreeChart L crossR19 (ProtectedEmbed.slot A crossFrames ts) e v)
    (Hw:∀ t,c.inventory t∈inventory)
    (hp:crossR19 p=true) (ha:crossR19 a=true) (hh:h<4) (hah:ah<4)
    (Hroot:Root=board L Stock.entities c.inventory e eh v vh
      (ProtectedEmbed.slot A crossFrames ts p) h (ProtectedEmbed.slot A crossFrames ts a) ah)
    (hpos:c.pos=channelNode z ⟨i,ctx.port⟩)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[j.val]!).1) h=some (channelNode z j)) :
    ∃ T n,Segments.Path (RawAction G) Root T n∧
      NetworkBoardRep.Rep G L nodeAt e eh v vh T c ∧
      T.player=ProtectedEmbed.slot A crossFrames ts (normalCutPoses[(i+2)%4]!).1 := by
  obtain ⟨T,u,n,Hrun,_,Hlocal,Hidx,_,Hm⟩:=actual_cross_visit_complete_some ctx
  have Hcheck:checkLive crossingGeometry u u.player u.cells[u.player]!.h=true :=
    (crossing_confined ctx.port ctx.root Hlocal).1
  have Hstate:=checkLive_exact_some Hcheck
  rw [Hroot] at Hm
  obtain ⟨b,bh,Hstep,hp',hb',Ht⟩:=crossing_return_board C hp ha hh hah Hidx Hstate Hm
  obtain ⟨hj4,_,_,_,hh4,hbh4⟩:=cross_cut_carrier Hidx Hstep
  obtain ⟨_,Hcp⟩:=generic_cut_index Hidx
  let fj:Fin 4:=⟨(i+2)%4,hj4⟩
  have he:fj=GadgetSource.opposite ⟨i,ctx.port⟩ := rfl
  have hSame : channelNode z fj=channelNode z ⟨i,ctx.port⟩ := by rw [he,channel_opposite]
  have Hn:=Hnode fj u.cells[u.player]!.h hh4
  change nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[(i+2)%4]!).1) _=some _ at Hn
  rw [Hcp,hSame,←hpos] at Hn
  have Hcarr:=crossing_entry_carrier (stocks:=c.inventory) (eh:=eh) (vh:=vh)
    Hsize C (cross_step_match19 ctx.geom ctx.rows) hj4
    (show normalCutPoses[(i+2)%4]! = (u.player,(normalCutPoses[(i+2)%4]!).2) from Prod.ext Hcp rfl) Hstep
  rw [←Ht] at Hcarr
  exact ⟨T,n,module_path (ModuleRunBridge.from_run Hrun),
    ⟨Hw,ProtectedEmbed.slot A crossFrames ts u.player,u.cells[u.player]!.h,
      ProtectedEmbed.slot A crossFrames ts b,bh,Hn,Ht,Hcarr.1,Hcarr.2.1,Hcarr.2.2⟩,
    by rw [Hcp];exact Hm.1.2.1⟩

end HyperbolicBugma.CrossNetworkCert
