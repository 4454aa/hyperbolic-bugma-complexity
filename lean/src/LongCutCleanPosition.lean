import LongCleanPosition
import ConcreteLift
import CutHeadingAudit
import ActualTypedReduction
namespace HyperbolicBugma.LongCutCleanPosition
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

open HyperbolicBugma.LongCleanPosition HyperbolicBugma.ConcreteLift
theorem long_cut_clean_position {S:Instance} {w:Nat} (B:Bandwidth S w)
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
    (Hplayer:s.player=ProtectedEmbed.slot A lockFrames ts (cutPoses[port.side.val]!).1)
    (Hheading:s.cells[s.player]!.h=(cutPoses[port.side.val]!).2)
    (Hnode:∀ j : Fin 4,∀ h<4,
       nodeAt (ProtectedEmbed.slot A lockFrames ts (cutPoses[j.val]!).1) h=some (loc B (.device ⟨port.block,j⟩)))
    (Hclean:c.inventory port.block∈cleanInventory)
    (Hallowed:LongLockLogic.allowed (LongLockLogic.label (c.inventory port.block)) port.side.val) :
    ∃ T n r,HyperbolicBugma.Segments.Path (RealFirstCompose.RawAction G) s T n∧r∈cleanInventory∧
      LongLockLogic.label r=LongLockLogic.flip (LongLockLogic.label (c.inventory port.block)) port.side.val∧
      Rep G L nodeAt e eh v vh T
        ⟨loc B (.device ⟨port.block,GadgetSource.opposite port.side⟩),changeStock c.inventory port.block r⟩ ∧
      T.player=ProtectedEmbed.slot A lockFrames ts (cutPoses[(GadgetSource.opposite port.side).val]!).1 := by
  obtain ⟨Hw,p,h,a,ah,Hnode0,Hs,C,Hfreep,Hfreea⟩:=Hrep
  let f:=ProtectedEmbed.slot A lockFrames ts
  obtain ⟨root,HrootState⟩:=root_exists (Hw port.block) port.side.isLt false
  obtain ⟨p0,h0,a0,ah0,Hc,Hstep,Hcar,Hctx⟩:=
    long_context_data_from_layout HG Hsize Hgeom Hn Hw Hreg Haddress Hgoal HE HV Hcut port.side.isLt HrootState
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
  have Hactual:ActualLockContext A ts G (c.inventory port.block) port.side.val false root s (cut nodeAt):=by
    rw [Hroot]
    simpa only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt Hh0] using actual_of_context Hctx
  have Hlocal:step longGeometry p0 h0=some (a0,ah0):=by
    simpa only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt Hh0] using Hstep
  obtain ⟨hp,ha,_,hh,hah⟩:=indexed_carrier long_cut_audit port.side.isLt Hc Hlocal
  exact long_clean_board_position B Hactual Hsize Hreg Haddress Hw hp ha hh hah Hroot Hnode Hclean Hallowed

end HyperbolicBugma.LongCutCleanPosition
