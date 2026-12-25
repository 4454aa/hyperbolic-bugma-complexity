import EndpointFastReduction
import CanonicalLevelForward
import SafeUntilGoal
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
open HyperbolicBugma.SafeUntilGoal HyperbolicBugma.EndpointReadyReduction
set_option maxHeartbeats 150000
set_option maxRecDepth 3000
attribute [local irreducible] fullG preparedArray fastPreparedArray centerVector

theorem actual_until_fast {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init R}
    (Hsize:L.size=(fullG fs).rows.size)
    (He:eh<4) (Hv:vh<4)
    (Hinit:NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh init (initialPhysical actualLongContract B))
    (Hready:R init .start (initialPhysical actualLongContract B).inventory)
    (D:DispatchUntil B (fullG fs) (cut nodeAt) (NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh))
    (Lifts:ReadyLifts B (fullG fs) R)
    (finish:∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
      ∃ t n,t.status=1∧Segments.Path (RawAction (fullG fs)) s t n)
    (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (N C D' b:Nat) (hN:fs.size≤C*(N+1))
    (hM:∀ i<fs.size,∃ j k:Nat,∃ v:Vec,j+k≤D'*(N+1) ∧ vn v<2^b ∧ fs[i]!.c0=shift (macroFrame j k) v) :
    ∃ I,fastLevel fs init=some I ∧ legalCenters I.centers ∧
      inputLength I≤(C*(30*D'+6*b+54))*(N+1)^2 ∧
      (solveInput I=true ↔ solvable S) := by
  obtain ⟨start,hs,Hrel,Hgood⟩:=rep_initial_typed Hsize He Hv Hinit
  have HL:LiveHero init:=by
    obtain ⟨_,p,h,a,ah,_,_,HC,_,_⟩:=Hinit
    intro _
    rw [HC.player,HC.hero]
    change (1:Nat)≠0
    decide
  obtain ⟨I,HI,hc,hlegal,HW⟩:=fastLevel_forward fs hv hn hg ho init Hgood HL
  have Heq:solveInput I=true ↔ solvable S:=by
    constructor
    · intro H
      classical
      by_cases Hno:solvable S
      · exact Hno
      exfalso
      have Hsafe:NoError (fullG fs) init:=by
        intro x n P d
        exact unsolvable_noerror B hS Hno D (fun _ _ h=>rep_live h) Hinit x n P d.val d.isLt
      obtain ⟨I',HI',_,hlegal',Hw⟩:=fastLevel_spec fs hv hn hg ho init Hgood HL Hsafe
      have hI:I=I':=Option.some.inj (HI.symm.trans HI')
      subst I'
      exact unsolvable_nowin B hS Hno D (fun _ _ h=>rep_live h) Hinit
        (Hw.mpr ((solveInput_correct I hlegal).mp H))
    · intro H
      exact HW (source_ready_success B hS Hready Lifts finish H)
  have hfast:fastPreparedArray fs=preparedArray fs:=by unfold fastPreparedArray; exact (prepared_fast fs hv hg ho).symm
  have Hsz:(fullG (fastPreparedArray fs)).rows.size=fs.size:=by
    exact (congrArg (fun a=> (fullG a).rows.size) hfast).trans (by rw [full_rows,GlobalGeometry.atlas_row_size,prepared_size])
  refine ⟨I,HI,hlegal,?_,Heq⟩
  apply grid_quadratic I N C D' b
  · exact Hsz.symm ▸ hN
  · intro i
    have hi:i.val<fs.size:=Nat.lt_of_lt_of_eq i.isLt Hsz
    obtain ⟨j,k,v,hjk,hv',hcoord⟩:=hM i.val hi
    refine ⟨j,k,v,hjk,hv',?_⟩
    have he0: I.centers[i]=(centerVector (fastPreparedArray fs))[i] := congrArg (fun cs=>cs[i]) hc
    have he1:=centers_entry (fastPreparedArray fs) i
    have he2:=congrArg (fun a:Array Frame=>a[i.val]!.c0) hfast
    exact he0.trans (he1.trans (he2.trans ((prepared_centers_eq fs hv i.val hi).symm.trans hcoord)))
#print axioms actual_until_fast
end HyperbolicBugma.EndpointInputReduction
