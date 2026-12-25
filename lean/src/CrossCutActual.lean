import CutHeadingAudit
import ActualTypedReduction
namespace HyperbolicBugma.CrossCutActual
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
attribute [local irreducible] crossingGeometry normalCutPoses crossR19 crossFrames inventory fullG
open HyperbolicBugma.ModuleContextAssembly HyperbolicBugma.CrossNetworkCert HyperbolicBugma.StripCrossingView

theorem crossing_cut_module {S:Instance} {w:Nat} (B:Bandwidth S w)
    {L:Layout} {nodeAt:Nat→Nat→Option Node} {A:ChartMove} {ts:Array Frame} {G:Geometry}
    {e eh v vh:Nat} {s:State} {c:Config Stock} {z:Nat×Nat} {i:Fin 4}
    (HG:G=fullG ts) (Hsize:L.size=G.rows.size)
    (Hgeom:ProtectedEmbed A crossFrames ts crossQ19) (Hn:crossingGeometry.rows.size≤G.rows.size)
    (F:FreeChart L crossR19 (ProtectedEmbed.slot A crossFrames ts) e v)
    (Hgoal:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (Hcut:∀ s q,crossR19 q=true→s.player=ProtectedEmbed.slot A crossFrames ts q→
      cut nodeAt s=chartCut normalCutPoses (ProtectedEmbed.slot A crossFrames ts) s)
    (Hrep:Rep G L nodeAt e eh v vh s c)
    (Hpos:c.pos=channelNode z i)
    (Hplayer:s.player=ProtectedEmbed.slot A crossFrames ts (normalCutPoses[i.val]!).1)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[j.val]!).1) h=some (channelNode z j)) :
    ∃ rev:Bool,s.cells[s.player]!.h=((normalCutPoses[i.val]!).2+if rev then 2 else 0)%4 ∧
      SafeModule actualLongContract B G (cut nodeAt) (Rep G L nodeAt e eh v vh) s c rev := by
  obtain ⟨Hw,p,h,a,ah,Hnode0,Hs,C,Hfreep,Hfreea⟩:=Hrep
  let f:=ProtectedEmbed.slot A crossFrames ts
  rcases Hc:normalCutPoses[i.val]! with ⟨p0,h0⟩
  have Hp0:s.player=f p0:=by simpa only [f,Hc,Prod.fst] using Hplayer
  have Hp:p=f p0:=C.player.symm.trans Hp0
  obtain ⟨j,Hj⟩:=indexed_cut cross_cut_audit i.isLt
  rw [Hc] at Hj
  have Hr:crossR19 p0=true:=(cut_member cross_cut_audit Hj).2.1
  have Hmatch:=cross_step_match19 Hgeom (HG ▸ full_rows ts)
  have Hfor:=Hmatch p0 h Hr C.headingBound
  change step G (f p0) h=(step crossingGeometry p0 h).map (fun x=>(f x.1,x.2)) at Hfor
  rw [←Hp,C.stepAhead] at Hfor
  obtain ⟨a0,ah0,Hlocal,Hglobal⟩:∃ a0 ah0,step crossingGeometry p0 h=some (a0,ah0)∧(a,ah)=(f a0,ah0) := by
    cases he:step crossingGeometry p0 h with
    | none=>simp [he] at Hfor
    | some z=>
      rcases z with ⟨a0,ah0⟩
      have Hg':(a,ah)=(f a0,ah0):=Option.some.inj (by simpa [he] using Hfor)
      exact ⟨a0,ah0,rfl,Hg'⟩
  obtain ⟨rev,Hrev⟩:=heading_from_check cross_heading_checked i.isLt C.headingBound Hc Hlocal
  obtain ⟨root,HrootState⟩:=crossing_initial_exists i.isLt rev
  obtain ⟨p1,h1,a1,ah1,Hc1,Hstep1,Hcar1,Hctx⟩:=
    cross_context_from_layout HG Hsize Hgeom Hn Hw F Hgoal Hcut i.isLt HrootState
  have Hpair:(p1,h1)=(p0,h0):=Hc1.symm.trans Hc
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj Hpair
  rw [←Hrev,Hlocal] at Hstep1
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj Hstep1)
  obtain ⟨Ha,Hah⟩:=Prod.mk.inj Hglobal
  have Hroot:s=board L Stock.entities c.inventory e eh v vh (f p1) ((h1+if rev then 2 else 0)%4) (f a0) ah0:=by
    rw [←Hrev,←Hp,←Ha,←Hah]
    exact Hs
  have Hactual:ActualCrossContextSome A ts G i.val rev root s (cut nodeAt):=by
    rw [Hroot]
    exact Hctx
  obtain ⟨hp,ha,_,hh,hah⟩:=indexed_carrier cross_cut_audit i.isLt Hc Hlocal
  have Hpos':c.pos=channelNode z ⟨i.val,Hactual.port⟩:=Hpos
  have Hmodule:=crossing_module_cert (K:=actualLongContract) B Hactual Hsize F Hw hp ha hh hah
    (show s=board L Stock.entities c.inventory e eh v vh (f p1) h (f a0) ah0 from by rwa [Hrev]) Hpos' Hnode
  have hActual:s.cells[s.player]!.h=h:=by rw [C.player,C.hero]
  exact ⟨rev,by rw [hActual,Hrev],cross_safe_module B Hactual Hmodule⟩

end HyperbolicBugma.CrossCutActual
