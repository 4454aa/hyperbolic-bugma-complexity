import CutHeadingAudit
import ActualTypedReduction
namespace HyperbolicBugma.LongCutActual
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry HyperbolicBugma.ModuleCutGeometry
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.ModuleEntryCarrier HyperbolicBugma.ModuleCutMap HyperbolicBugma.ModuleReturnBoard
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.LongContextData HyperbolicBugma.LongNetworkCertified HyperbolicBugma.LongNetworkCert
open HyperbolicBugma.CutHeadingAudit HyperbolicBugma.ActualTypedReduction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StripStockCore HyperbolicBugma.StripRoutes
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.ConcreteStockNetwork
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
attribute [local irreducible] longGeometry longRows cutPoses lockR19 lockFrames inventory fullG

/-- Any actual canonical-stock board at a protected lock cut is exactly
one of the audited entry configurations, regardless of its arrival
heading. Thus the chosen nonoutward action is a real module visit. -/
theorem long_cut_module {S:Instance} {w:Nat} (B:Bandwidth S w)
    {L:Layout} {nodeAt:Nat→Nat→Option Node} {A:ChartMove} {ts:Array Frame} {G:Geometry}
    {e eh v vh:Nat} {s:State} {c:Config Stock} {port:Port}
    (HG:G=fullG ts) (Hsize:L.size=G.rows.size)
    (Hgeom:ProtectedEmbed A lockFrames ts lockQ19) (Hn:longGeometry.rows.size≤G.rows.size)
    (Hreg:∀ q,L.localRegion port.block q=lockR19 q)
    (Haddress:L.address port.block=ProtectedEmbed.slot A lockFrames ts)
    (Hgoal:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (HE:L.owner e=none) (HV:L.owner v=none)
    (Hcut:∀ s q,lockR19 q=true→s.player=ProtectedEmbed.slot A lockFrames ts q→
      cut nodeAt s=chartCut cutPoses (ProtectedEmbed.slot A lockFrames ts) s)
    (Hrep:Rep G L nodeAt e eh v vh s c)
    (Hpos:c.pos=loc B (.device port)) (Hlock:isLock S port.block)
    (Hplayer:s.player=ProtectedEmbed.slot A lockFrames ts (cutPoses[port.side.val]!).1)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩))) :
    ∃ rev:Bool,s.cells[s.player]!.h=((cutPoses[port.side.val]!).2+if rev then 2 else 0)%4 ∧
      SafeModule actualLongContract B G (cut nodeAt) (Rep G L nodeAt e eh v vh) s c rev := by
  obtain ⟨Hw,p,h,a,ah,Hnode0,Hs,C,Hfreep,Hfreea⟩:=Hrep
  let f:=ProtectedEmbed.slot A lockFrames ts
  rcases Hc:cutPoses[port.side.val]! with ⟨p0,h0⟩
  have Hp0:s.player=f p0:=by simpa only [f,Hc,Prod.fst] using Hplayer
  have Hp:p=f p0:=C.player.symm.trans Hp0
  obtain ⟨j,Hj⟩:=indexed_cut long_cut_audit port.side.isLt
  rw [Hc] at Hj
  have Hr:lockR19 p0=true:=(cut_member long_cut_audit Hj).2.1
  have Hmatch:=lock_step_match19 Hgeom (HG ▸ full_rows ts)
  have Hfor:=Hmatch p0 h Hr C.headingBound
  change step G (f p0) h=(step longGeometry p0 h).map (fun x=>(f x.1,x.2)) at Hfor
  rw [←Hp,C.stepAhead] at Hfor
  obtain ⟨a0,ah0,Hlocal,Hglobal⟩:∃ a0 ah0,step longGeometry p0 h=some (a0,ah0)∧(a,ah)=(f a0,ah0) := by
    cases he:step longGeometry p0 h with
    | none=>simp [he] at Hfor
    | some z=>
      rcases z with ⟨a0,ah0⟩
      have Hg':(a,ah)=(f a0,ah0):=Option.some.inj (by simpa [he] using Hfor)
      exact ⟨a0,ah0,rfl,Hg'⟩
  obtain ⟨rev,Hrev⟩:=heading_from_check long_heading_checked port.side.isLt C.headingBound Hc Hlocal
  obtain ⟨root,HrootState⟩:=root_exists (Hw port.block) port.side.isLt rev
  obtain ⟨p1,h1,a1,ah1,Hc1,Hstep1,Hcar1,Hctx⟩:=
    long_context_data_from_layout HG Hsize Hgeom Hn Hw Hreg Haddress Hgoal HE HV Hcut port.side.isLt HrootState
  have Hpair:(p1,h1)=(p0,h0):=Hc1.symm.trans Hc
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj Hpair
  rw [←Hrev,Hlocal] at Hstep1
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj Hstep1)
  obtain ⟨Ha,Hah⟩:=Prod.mk.inj Hglobal
  have Hroot:s=board L Stock.entities c.inventory e eh v vh (f p1) ((h1+if rev then 2 else 0)%4) (f a0) ah0:=by
    rw [←Hrev,←Hp,←Ha,←Hah]
    exact Hs
  have Hactual:ActualLockContext A ts G (c.inventory port.block) port.side.val rev root s (cut nodeAt):=by
    rw [Hroot]
    exact actual_of_context Hctx
  obtain ⟨hp,ha,_,hh,hah⟩:=indexed_carrier long_cut_audit port.side.isLt Hc Hlocal
  have Hmodule:=long_module_cert B Hactual Hsize Hreg Haddress Hw hp ha hh hah
    (show s=board L Stock.entities c.inventory e eh v vh (f p1) h (f a0) ah0 from by rwa [Hrev]) Hpos Hlock Hnode
  have hActual:s.cells[s.player]!.h=h:=by rw [C.player,C.hero]
  exact ⟨rev,by rw [hActual,Hrev],long_safe_module B Hactual Hmodule⟩

end HyperbolicBugma.LongCutActual
