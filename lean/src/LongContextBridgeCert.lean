import NetworkBoardRep
import ModuleRunBridge
import LongActualVisitSome
import ConcreteStockNetwork
import LongContextData
namespace HyperbolicBugma.LongContextBridgeCert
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
open HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.GadgetSource
open HyperbolicBugma.StripCrossingView HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLockLogic HyperbolicBugma.LongContextData
attribute [local irreducible] longGeometry longRows cutPoses lockR19 lockFrames inventory cleanInventory
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

theorem long_context_bridge {A ts G r i rev s Root Cut}
    (ctx : ActualLockContext A ts G r i rev s Root Cut) :
    Bridge longGeometry G s Root rev LongLock.isCut Cut
      (moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root) := by
  obtain ⟨e,eh,v,vh,hsen,he,hv⟩:=ctx.sentinel
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
    intro w k d hw hc hd hs
    exact long_all_certified ctx.audit ctx.stock ctx.port ctx.root hw hc hd hs
  intro w W k d hw hW hc hd hs
  exact sentinelFrameBridge_live_certified (Cut:=Cut) ctx.geom.injective ctx.relate
    (allDirectionMatchOff (lock_step_match19 ctx.geom ctx.rows)) (long_sweep_contract19 ctx.geom ctx.sweep)
    ctx.size hcert (longRootLive ctx.stock ctx.port ctx.root) hsen he hv hw hW hc hd hs

/-- Every permitted action within one actual long lock is nonwinning.
This is the arbitrary-prefix version, including a distinguished root,
not merely the terminal soundness certificate. -/
theorem long_context_noWin {A ts G r i rev s Root Cut}
    (ctx : ActualLockContext A ts G r i rev s Root Cut)
    {W : Option State} {k d : Nat} (hRun : Run G Root rev Cut W k)
    (hcu : W.any Cut=false) (hd : d<4)
    (hskip : (W.isNone && d==(if rev then 0 else 2))=false)
    {T : State} (ht : transition G (W.getD Root) d=.ok (some T)) : T.status≠1 := by
  have hbri : Bridge longGeometry G s Root rev LongLock.isCut Cut
      (moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root) := long_context_bridge ctx
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
    intro w k d hw hc hd hskip
    exact long_all_certified ctx.audit ctx.stock ctx.port ctx.root hw hc hd hskip
  have hL:=longRootLive ctx.stock ctx.port ctx.root
  have hc : ReachCut longGeometry s rev LongLock.isCut Cut
      (moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root) := by
    intro w W k hw hW
    exact certifiedReachCut_some hcert hL ctx.cut hw hW
  have hstatus : ∀ s t,moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  obtain ⟨w,hlocal,hm⟩:=reflect_reachCut hc hstatus hbri hRun
  have hcl : w.any LongLock.isCut=false := (hc hlocal hm).trans hcu
  have hsk : (w.isNone && d==(if rev then 0 else 2))=false := by rw [isNone_rel hm];exact hskip
  obtain ⟨u,hu,hm'⟩:=result_right (hbri hlocal hm hcl hd hsk) ht
  obtain ⟨ans,ha,hsafe⟩:=LongLock.long_lock_safe_actions ctx.stock ctx.port ctx.root hlocal hcl hd hsk
  have he:ans=some u:=by rw [hu] at ha;exact (Except.ok.inj ha).symm
  have hh:=hsafe u he
  rw [←hstatus u T hm']
  omega


theorem ContextData.actual {A ts G r i rev s Root Cut}
    (H:ContextData A ts G r i rev s Root Cut)
    (Ha:∀ b,b<4→longSharedBatchAudit b=true) :
    ActualLockContext A ts G r i rev s Root Cut :=
  ⟨H.geom,H.rows,H.sweep,H.stock,H.port,H.root,H.relate,H.size,Ha,H.sentinel,H.cut⟩

theorem some_run_live {g:Geometry} {s u:State} {rev:Bool} {cut:State→Bool} {n:Nat}
    (H:Run g s rev cut (some u) n) : u.status=0 := by
  cases H with
  | snoc _ _ _ _ _ hh=>exact hh

end HyperbolicBugma.LongContextBridgeCert
