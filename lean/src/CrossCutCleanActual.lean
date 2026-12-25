import CutHeadingAudit
import ActualTypedReduction
namespace HyperbolicBugma.CrossCutCleanActual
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

theorem crossing_cut_clean_lift {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {A:ChartMove} {ts:Array Frame} {G:Geometry} {e eh v vh:Nat} {s:State}
    {c:Config Stock} {z:Nat×Nat} {i:Fin 4}
    (HG:G=fullG ts) (Hsize:L.size=G.rows.size)
    (Hgeom:ProtectedEmbed A crossFrames ts crossQ19) (Hn:crossingGeometry.rows.size≤G.rows.size)
    (F:FreeChart L crossR19 (ProtectedEmbed.slot A crossFrames ts) e v)
    (Hgoal:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (Hcut:∀ s q,crossR19 q=true→s.player=ProtectedEmbed.slot A crossFrames ts q→
      cut nodeAt s=chartCut normalCutPoses (ProtectedEmbed.slot A crossFrames ts) s)
    (Hrep:Rep G L nodeAt e eh v vh s c)
    (Hpos:c.pos=channelNode z i)
    (Hplayer:s.player=ProtectedEmbed.slot A crossFrames ts (normalCutPoses[i.val]!).1)
    (Hheading:s.cells[s.player]!.h=(normalCutPoses[i.val]!).2)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A crossFrames ts (normalCutPoses[j.val]!).1) h=some (channelNode z j)) :
    ∃ T n,HyperbolicBugma.Segments.Path (RealFirstCompose.RawAction G) s T n∧
      Rep G L nodeAt e eh v vh T c ∧
      T.player=ProtectedEmbed.slot A crossFrames ts (normalCutPoses[(i.val+2)%4]!).1 := by
  obtain ⟨Hw,p,h,a,ah,Hnode0,Hs,C,Hfreep,Hfreea⟩:=Hrep
  let f:=ProtectedEmbed.slot A crossFrames ts
  obtain ⟨root,HrootState⟩:=crossing_initial_exists i.isLt false
  obtain ⟨p0,h0,a0,ah0,Hc,Hstep,Hcar,Hctx⟩:=
    cross_context_from_layout HG Hsize Hgeom Hn Hw F Hgoal Hcut i.isLt HrootState
  have Hp:p=f p0:=by rw [←C.player,Hplayer,Hc]
  have Hh:h=h0:=by
    rw [C.player,C.hero,Hc] at Hheading
    exact Hheading
  have Hh0:h0<4:=Hh ▸ C.headingBound
  have Hcar':Carrier G (board L Stock.entities c.inventory e eh v vh (f p0) h0 (f a0) ah0)
      (f p0) h0 (f a0) ah0:=by simpa only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt Hh0] using Hcar
  have HstepA:step G (f p0) h0=some (a,ah):=by rw [←Hp,←Hh];exact C.stepAhead
  have Hpair:(a,ah)=(f a0,ah0):=Option.some.inj (HstepA.symm.trans Hcar'.stepAhead)
  obtain ⟨Ha,Hah⟩:=Prod.mk.inj Hpair
  have Hroot:s=board L Stock.entities c.inventory e eh v vh (f p0) h0 (f a0) ah0:=by rw [←Hp,←Hh,←Ha,←Hah];exact Hs
  have Hactual:ActualCrossContextSome A ts G i.val false root s (cut nodeAt):=by
    rw [Hroot]
    simpa only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt Hh0] using Hctx
  have Hlocal:step crossingGeometry p0 h0=some (a0,ah0):=by
    simpa only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt Hh0] using Hstep
  obtain ⟨hp,ha,_,hh,hah⟩:=indexed_carrier cross_cut_audit i.isLt Hc Hlocal
  exact crossing_clean_board Hactual Hsize F Hw hp ha hh hah Hroot Hpos Hnode

end HyperbolicBugma.CrossCutCleanActual
