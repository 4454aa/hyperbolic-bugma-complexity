import EndpointCanonicalReduction
import CanonicalLevelFast
namespace HyperbolicBugma.EndpointInputReduction
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.BoardGoodInitial
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullGeometry HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.InputResolve
open HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.RawGauge
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound HyperbolicBugma.InputLength
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.Periodic HyperbolicBugma.ActualInputStep
set_option maxHeartbeats 100000
set_option maxRecDepth 2000
attribute [local irreducible] fullG preparedArray fastPreparedArray centerVector

theorem actual_endpoint_fast {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:EndpointData B hS fs L nodeAt e eh v vh init)
    (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (N C D' b:Nat) (hN:fs.size≤C*(N+1))
    (hM:∀ i<fs.size,∃ j k:Nat,∃ v:Vec,j+k≤D'*(N+1) ∧ vn v<2^b ∧ fs[i]!.c0=shift (macroFrame j k) v) :
    ∃ I,fastLevel fs init=some I ∧ legalCenters I.centers ∧
      inputLength I≤(C*(30*D'+6*b+54))*(N+1)^2 ∧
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
  obtain ⟨I,HI,hc,hlegal,HW⟩:=fastLevel_spec fs hv hn hg ho init Hgood HL Hsafe
  have hfast:fastPreparedArray fs=preparedArray fs:=by unfold fastPreparedArray; exact (prepared_fast fs hv hg ho).symm
  have Hsize:(fullG (fastPreparedArray fs)).rows.size=fs.size:=by
    exact (congrArg (fun a=> (fullG a).rows.size) hfast).trans (by rw [full_rows,GlobalGeometry.atlas_row_size,prepared_size])
  refine ⟨I,HI,hlegal,?_,(solveInput_correct I hlegal).trans (HW.symm.trans HE)⟩
  apply grid_quadratic I N C D' b
  · exact Hsize.symm ▸ hN
  · intro i
    have hi:i.val<fs.size:=Nat.lt_of_lt_of_eq i.isLt Hsize
    obtain ⟨j,k,v,hjk,hv',hcoord⟩:=hM i.val hi
    refine ⟨j,k,v,hjk,hv',?_⟩
    have he0: I.centers[i]=(centerVector (fastPreparedArray fs))[i] := congrArg (fun cs=>cs[i]) hc
    have he1:=centers_entry (fastPreparedArray fs) i
    have he2:=congrArg (fun a:Array Frame=>a[i.val]!.c0) hfast
    exact he0.trans (he1.trans (he2.trans ((prepared_centers_eq fs hv i.val hi).symm.trans hcoord)))

#print axioms actual_endpoint_fast
end HyperbolicBugma.EndpointInputReduction
