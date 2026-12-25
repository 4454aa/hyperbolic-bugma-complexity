import NetworkBoardRep
import ModuleRunBridge
import LongActualVisitSome
import ConcreteStockNetwork
import LongContextData
import LongContextBridgeCert
namespace HyperbolicBugma.LongReturnRep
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
set_option maxHeartbeats 15000
open HyperbolicBugma.LongContextBridgeCert

theorem long_return_rep {S:Instance} {w:Nat} (B:Bandwidth S w)
    {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A ts G i rev s Root Cut} {e eh v vh p h a ah : Nat}
    {c:Config Stock} {port:Port} {u T:State} {j b bh:Nat} {r:Stock}
    (ctx:ActualLockContext A ts G (c.inventory port.block) i rev s Root Cut)
    (Hsize:L.size=G.rows.size)
    (Hreg:∀ q,L.localRegion port.block q=lockR19 q)
    (Haddress:L.address port.block=ProtectedEmbed.slot A lockFrames ts)
    (Hw:∀ t,c.inventory t∈inventory)
    (hp:lockR19 p=true) (ha:lockR19 a=true) (hh:h<4) (hah:ah<4)
    (Hroot:Root=board L Stock.entities c.inventory e eh v vh
      (ProtectedEmbed.slot A lockFrames ts p) h (ProtectedEmbed.slot A lockFrames ts a) ah)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩)))
    (Hidx:cutIndexLong u=some j) (Hstep:step longGeometry u.player u.cells[u.player]!.h=some (b,bh))
    (Hlive:u.status=0) (Hinv:r∈inventory)
    (Hm:moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u T)
    (Hpay:∀ q,lockR19 q=true→T.cells[ProtectedEmbed.slot A lockFrames ts q]! =
      mapEntity (fun _=>0) q (objectCell (returnPayload u r b bh) q)) :
    ∃ hj:j<4,NetworkBoardRep.Rep G L nodeAt e eh v vh T
      ⟨loc B (.device ⟨port.block,⟨j,hj⟩⟩),changeStock c.inventory port.block r⟩ := by
  have hs := long_cut_carrier Hidx Hstep
  obtain ⟨hj4,_,_,_,hh4,hbh4⟩:=hs
  refine ⟨hj4,?_⟩
  rw [Hroot,←Haddress] at Hm
  rw [←Haddress] at Hpay
  have Hm' : moduleRel lockR19 (L.address port.block) (fun _=>0)
      (board L Stock.entities c.inventory e eh v vh (L.address port.block p) h (L.address port.block a) ah) u T := by
    simpa only [←Haddress] using Hm
  have Hpay' : ∀ q,lockR19 q=true→T.cells[L.address port.block q]! =
      mapEntity (fun _=>0) q (objectCell (r.entities++[(u.player,1,u.cells[u.player]!.h),(b,103,bh)]) q) := by
    intro q hq
    exact Hpay q hq
  have Ht:=long_return_board (L:=L) (stocks:=c.inventory) (i:=port.block) (e:=e) (eh:=eh) (v:=v) (vh:=vh) (r:=r)
    Hreg hp ha hh hah Hidx Hstep Hlive Hm' Hpay' 
  obtain ⟨_,Hcp⟩:=generic_cut_index (poses:=cutPoses) (p:=u.player) (j:=j) Hidx
  let fj:Fin 4:=⟨j,hj4⟩
  have Hn:=Hnode fj u.cells[u.player]!.h hh4
  change nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j]!).1) _=some _ at Hn
  rw [Hcp,←Haddress] at Hn
  have Hinv' : ∀ k,changeStock c.inventory port.block r k∈inventory := by
    intro k
    by_cases he:k=port.block <;> simp [changeStock,GadgetSource.update,he,Hw,Hinv]
  have Hmatch:StepMatch (fun q=>lockR19 q=true) (L.address port.block) longGeometry G := by
    rw [Haddress];exact lock_step_match19 ctx.geom ctx.rows
  have Hpair : cutPoses[j]! = (u.player,(cutPoses[j]!).2) := by
    rcases hp0:cutPoses[j]! with ⟨x,y⟩
    rw [hp0] at Hcp
    change x=u.player at Hcp
    exact congrArg (fun n=> (n,y)) Hcp
  let stocks:=changeStock c.inventory port.block r
  have Hcarr : Carrier G (board L Stock.entities stocks e eh v vh
      (L.address port.block u.player) u.cells[u.player]!.h (L.address port.block b) bh)
      (L.address port.block u.player) u.cells[u.player]!.h (L.address port.block b) bh ∧
      stationary L Stock.entities stocks e eh v vh (L.address port.block u.player)=none ∧
      stationary L Stock.entities stocks e eh v vh (L.address port.block b)=none := by
    exact @long_entry_carrier L stocks port.block u.player (cutPoses[j]!).2 u.cells[u.player]!.h b bh e eh v vh j G
      Hsize Hreg Hinv' Hmatch hj4 Hpair Hstep
  exact ⟨Hinv',L.address port.block u.player,u.cells[u.player]!.h,L.address port.block b,bh,
      Hn,Ht,Ht.symm ▸ Hcarr.1,Hcarr.2.1,Hcarr.2.2⟩

end HyperbolicBugma.LongReturnRep
