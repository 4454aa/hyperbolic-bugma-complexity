import EndpointInputReduction
import CanonicalLevelInput
import GridOutputLength
namespace HyperbolicBugma.EndpointInputReduction
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.ConcreteLift HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.CarrierActions HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport
open HyperbolicBugma.LockedBoardReturns HyperbolicBugma.RegionalSnapshot HyperbolicBugma.FullBridge
open HyperbolicBugma.RestrictedStateRel HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullGeometry HyperbolicBugma.Physical
open HyperbolicBugma.BoardGoodInitial HyperbolicBugma.ActualInputStep
open HyperbolicBugma.GuardGeometry HyperbolicBugma.LockedInventory HyperbolicBugma.StripRoutes
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.InputResolve
open HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.RawGauge
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound HyperbolicBugma.InputLength
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.Periodic
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

theorem actual_endpoint_canonical {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:EndpointData B hS fs L nodeAt e eh v vh init)
    (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one) :
    let ts:=preparedArray fs
    ∃ I:LevelInput (fullG ts).rows.size,
      I.centers=centerVector ts ∧ legalCenters I.centers ∧
      (∀ i:Fin (fullG ts).rows.size,I.floors[i]=none) ∧
      (solveInput I=true ↔ solvable S) := by
  obtain ⟨start,hs,Hrel,Hgood⟩:=rep_initial_typed D.size D.enemyHeading D.supportHeading D.initial
  let Ds:=dispatch_of_cases B D.size D.goal D.cases
  have Hsafe:NoError (fullG fs) init:=by
    intro x k P d
    exact all_reachable_no_error actualLongContract B Ds D.initial P d.val d.isLt
  have HE:=endpoint_source_iff B hS D.initial (fun _ _ h=>rep_cut h) (fun _ _ h=>rep_live h) Ds D.lifts D.finish
  have HL:LiveHero init:=by
    obtain ⟨_,p,h,a,ah,_,_,HC,_,_⟩:=D.initial
    intro _
    rw [HC.player,HC.hero]
    change (1:Nat)≠0
    decide
  obtain ⟨I,hc,hlegal,hfloors,hstate,HI⟩:=canonical_level_win fs hv hn hg ho init Hgood HL Hsafe
  exact ⟨I,hc,hlegal,hfloors,(solveInput_correct I hlegal).trans (HI.symm.trans HE)⟩

theorem actual_endpoint_polynomial {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:EndpointData B hS fs L nodeAt e eh v vh init)
    (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (N C D' b:Nat) (hN:fs.size≤C*(N+1))
    (hM:∀ i<fs.size,∃ j k:Nat,∃ v:Vec,j+k≤D'*(N+1) ∧ vn v<2^b ∧ fs[i]!.c0=shift (macroFrame j k) v) :
    let ts:=preparedArray fs
    ∃ I:LevelInput (fullG ts).rows.size, legalCenters I.centers ∧
      inputLength I≤(C*(30*D'+6*b+54))*(N+1)^2 ∧
      (solveInput I=true ↔ solvable S) := by
  dsimp only
  obtain ⟨I,hc,hlegal,_,H⟩:=actual_endpoint_canonical B hS D hv hn hg ho
  refine ⟨I,hlegal,?_,H⟩
  apply grid_quadratic I N C D' b
  · rw [full_rows,GlobalGeometry.atlas_row_size,prepared_size]
    exact hN
  · intro i
    have hi:i.val<fs.size:=by
      have hsize:(fullG (preparedArray fs)).rows.size=fs.size:=by rw [full_rows,GlobalGeometry.atlas_row_size,prepared_size]
      exact Nat.lt_of_lt_of_eq i.isLt hsize
    obtain ⟨j,k,v,hjk,hv',hcoord⟩:=hM i.val hi
    refine ⟨j,k,v,hjk,hv',?_⟩
    rw [hc,centers_entry,←prepared_centers_eq fs hv i.val hi,hcoord]

#print axioms actual_endpoint_canonical
#print axioms actual_endpoint_polynomial

end HyperbolicBugma.EndpointInputReduction
