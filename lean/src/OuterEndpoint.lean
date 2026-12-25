import OuterTerminalCore
import OuterReachCase
import CutTransportEnd
import GlobalCut
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FastDistances HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions
set_option maxHeartbeats 2000000

/-- Actual reached cut points have a canonical target seed. The target's
logical stock is precisely the initial stock of the empty transport. -/
theorem TimerCutData.outer_reached_cut {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    {p h a ah i : Nat}
    (C : Carrier (timerInitialGeometry n) (timerBoard n D.get p (timerCarry p h a ah) D.goal) p h a ah)
    (hc : globalLiveCut n (timerBoard n D.get p (timerCarry p h a ah) D.goal)=true)
    (w : FastDistances.Walk (next U (2*(8*D.l+4*D.b+D.j)+(if D.rev then 1 else 0))) (special U) (4*p+h) i) :
    ∃ E : TimerCutData n,
      timerBoard n D.get p (timerCarry p h a ah) D.goal=E.phys ∧
      stockLabels n E.get=stockLabels n D.get ∧ U.ports[2*(8*E.l+4*E.b+E.j)+(if E.rev then 1 else 0)]! =4*p+h := by
  let k:=4*D.b+D.j
  let r:=if D.rev then 1 else 0
  have hk:k<8:=by have:=D.hb;have:=D.hj;dsimp [k];omega
  have hr:r<2:=by dsimp [r];cases D.rev <;> decide
  have hp:p<(pFrames n).size:=by
    have H:=C.pBound
    rwa [timerBoard_size,periodic_rows_size] at H
  have hcut:=global_network_cut hn hU (s:=timerBoard n D.get p (timerCarry p h a ah) D.goal)
    (by simpa only [timerBoard_player] using hp)
  rw [hc,timerBoard_player] at hcut
  have hw : FastDistances.Walk (next U (2*(8*D.l+k)+r)) (special U) (4*p+h) i := by
    simpa [k,r,Nat.add_assoc] using w
  obtain ⟨l',hl',k',hk',r',hr',hport⟩:=
    outer_reached_port_of_walk hn hT hU hcheck hsingle D.hl hk hr hp C.headingBound hcut hw
  let b:=k'/4
  let j:=k'%4
  have hb:b<2:=by dsimp [b];omega
  have hj:j<4:=by dsimp [j];omega
  have he : 2*(8*l'+k')+r'=2*(8*l'+4*b+j)+r':=by dsimp [b,j];omega
  rw [he] at hport
  obtain ⟨E,hE,ha,hrev,_⟩:=D.transport_end hn hU hl' hb hj hr' C.headingBound hport C
  have hpos:=congrArg RecursivePhysical.State.port ha
  have hstock:=congrArg RecursivePhysical.State.stock ha
  change 8*E.l+4*E.b+E.j=8*l'+4*b+j at hpos
  have hrootEq:2*(8*E.l+4*E.b+E.j)+(if E.rev then 1 else 0)=2*(8*l'+4*b+j)+r':=by rw [hrev];omega
  exact ⟨E,hE.symm,hstock,by rw [hrootEq,hport]⟩

end HyperbolicBugma.GlobalTransport
