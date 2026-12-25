import NetworkBoardRep
import ModuleRunBridge
import LongActualVisitSome
import ConcreteStockNetwork
import LongContextData
import LongReturnRep
namespace HyperbolicBugma.LongNetworkCert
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
open HyperbolicBugma.LongContextBridgeCert HyperbolicBugma.LongReturnRep

theorem long_module_cert {S:Instance} {w:Nat} (B:Bandwidth S w)
    {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A ts G rev s Root Cut} {e eh v vh p h a ah : Nat}
    {c:Config Stock} {port:Port}
    (ctx:ActualLockContext A ts G (c.inventory port.block) port.side.val rev s Root Cut)
    (Hsize:L.size=G.rows.size)
    (Hreg:∀ q,L.localRegion port.block q=lockR19 q)
    (Haddress:L.address port.block=ProtectedEmbed.slot A lockFrames ts)
    (Hw:∀ t,c.inventory t∈inventory)
    (hp:lockR19 p=true) (ha:lockR19 a=true) (hh:h<4) (hah:ah<4)
    (Hroot:Root=board L Stock.entities c.inventory e eh v vh
      (ProtectedEmbed.slot A lockFrames ts p) h (ProtectedEmbed.slot A lockFrames ts a) ah)
    (hpos:c.pos=loc B (.device port)) (Hlock:isLock S port.block)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩))) :
    ModuleCert actualLongContract B G Cut (NetworkBoardRep.Rep G L nodeAt e eh v vh) Root c rev := by
  refine ⟨?_,?_⟩
  · intro v n d t hr hc hd hs ht
    exact long_context_noWin ctx (ModuleRunBridge.to_run hr) hc hd hs ht
  · intro T n hRun hCut
    obtain ⟨u,j,r,b,bh,Hrun,Hidx,Hret,Hinv,_,Hm,Hstep,Hpay⟩:=actual_lock_visit_sound ctx (ModuleRunBridge.to_run hRun) hCut
    obtain ⟨hj,Hrep⟩:=long_return_rep B ctx Hsize Hreg Haddress Hw hp ha hh hah Hroot Hnode Hidx Hstep
      (some_run_live Hrun) Hinv Hm Hpay
    have hvisit : actualLongContract.visitsLock (c.inventory port.block) port.side.val j r :=
      ⟨rev,s,u,n,ctx.root,Hrun,Hidx,Hret⟩
    have hst : PhysicalStep actualLongContract B ⟨loc B (.device port),c.inventory⟩
        ⟨loc B (.device ⟨port.block,⟨j,hj⟩⟩),changeStock c.inventory port.block r⟩ :=
      PhysicalStep.enter port ⟨j,hj⟩ r c.inventory Hlock hvisit
    have he : (⟨loc B (.device port),c.inventory⟩:Config Stock)=c := by cases c; simp_all
    rw [he] at hst
    exact ⟨_,Hrep,Reach.snoc (Reach.refl _) hst⟩

theorem long_clean_board {S:Instance} {w:Nat} (B:Bandwidth S w)
    {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A ts G s Root Cut} {e eh v vh p h a ah : Nat}
    {c:Config Stock} {port:Port}
    (ctx:ActualLockContext A ts G (c.inventory port.block) port.side.val false s Root Cut)
    (Hsize:L.size=G.rows.size)
    (Hreg:∀ q,L.localRegion port.block q=lockR19 q)
    (Haddress:L.address port.block=ProtectedEmbed.slot A lockFrames ts)
    (Hw:∀ t,c.inventory t∈inventory)
    (hp:lockR19 p=true) (ha:lockR19 a=true) (hh:h<4) (hah:ah<4)
    (Hroot:Root=board L Stock.entities c.inventory e eh v vh
      (ProtectedEmbed.slot A lockFrames ts p) h (ProtectedEmbed.slot A lockFrames ts a) ah)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩)))
    (Hclean:c.inventory port.block∈cleanInventory)
    (Hallowed:LongLockLogic.allowed (label (c.inventory port.block)) port.side.val) :
    ∃ T n r,Segments.Path (RawAction G) Root T n∧r∈cleanInventory∧
      NetworkBoardRep.Rep G L nodeAt e eh v vh T
        ⟨loc B (.device ⟨port.block,GadgetSource.opposite port.side⟩),changeStock c.inventory port.block r⟩ := by
  obtain ⟨T,u,n,j,r,Hrun,_,Hlocal,Hidx,Hopp,Hret,Hclean',_,Hm⟩:=actual_lock_visit_complete ctx Hclean Hallowed
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s false LongLock.isCut := by
    intro v m d hv hcut hd hskip
    exact long_all_certified ctx.audit ctx.stock ctx.port ctx.root hv hcut hd hskip
  have hlive:=sourceRun_live_certified hcert (longRootLive ctx.stock ctx.port ctx.root) Hlocal
  obtain ⟨b,bh,Hstep,Hpay⟩:=returned_chart_payload Hret hlive Hm.1
  obtain ⟨hj,Hrep⟩:=long_return_rep B ctx Hsize Hreg Haddress Hw hp ha hh hah Hroot Hnode Hidx Hstep
    (some_run_live Hlocal) (clean_is_inventory Hclean') Hm Hpay
  have hej : (⟨j,hj⟩:Fin 4)=GadgetSource.opposite port.side := Fin.ext (Hopp.trans (opposite_code _).symm)
  rw [hej] at Hrep
  exact ⟨T,n,r,module_path (ModuleRunBridge.from_run Hrun),Hclean',Hrep⟩

end HyperbolicBugma.LongNetworkCert
