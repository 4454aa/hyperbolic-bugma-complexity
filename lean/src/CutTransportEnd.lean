import CutCarrierTransport
import TimerTransportProjection
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames cuts lockRows seeds clean

/-- Any actual clean transportation to a physical endpoint can be
re-expressed as the correct planted seed, with exact unchanged stock. -/
theorem TimerCutData.transport_end {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {T : Network} (hT : buildPeriodic n=some T) {l b j r p h a ah : Nat}
    (hl : l<n) (hb : b<2) (hj : j<4) (hr : r<2) (hh : h<4)
    (hp : T.ports[2*(8*l+4*b+j)+r]! = 4*p+h)
    (C : Carrier (timerInitialGeometry n) (timerBoard n d.get p (timerCarry p h a ah) d.goal) p h a ah) :
    ∃ D : TimerCutData n,
      D.phys=timerBoard n d.get p (timerCarry p h a ah) d.goal ∧
      D.abs=⟨8*l+4*b+j,stockLabels n d.get⟩ ∧
      (if D.rev then 1 else 0)=r ∧ (d.clean→D.clean) := by
  let rev:=r==1
  obtain ⟨D,hDl,hDb,hDj,hDr,hG,hstock,hlabel,hclean⟩:=d.replant hl hb hj rev
  have he:(if D.rev then 1 else 0)=r:=by
    rw [hDr]
    have hr':r=0∨r=1:=by omega
    rcases hr' with rfl|rfl <;> rfl
  have hpose:=D.real_port_pose hn hT
  rw [hDl,hDb,hDj,he,hp] at hpose
  have hH:compactHeading n D.l D.b D.c.p D.c.h<4:=inverseGauge_lt _ _ _
  have hpos : p=compactIndex n D.l D.b D.c.p ∧ h=compactHeading n D.l D.b D.c.p D.c.h := by
    rw [hDl,hDb] at hH ⊢
    omega
  have hC':Carrier (timerInitialGeometry n) (timerBoard n d.get p (timerCarry p h a ah) D.goal) p h a ah:=by rwa [hG]
  have hEq:=D.samePose hn hstock hpos hC'
  rw [hG] at hEq
  refine ⟨D,hEq.symm,?_,he,hclean⟩
  unfold TimerCutData.abs logicalBoard
  rw [hDl,hDb,hDj,hlabel]
  rfl
end HyperbolicBugma.GlobalTransport
