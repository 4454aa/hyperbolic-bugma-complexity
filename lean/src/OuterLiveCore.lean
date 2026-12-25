import WeakOuter
import OuterActualStep
import OuterFirstCore
import OuterEndpoint
import OuterGraphStep
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FastDistances HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit HyperbolicBugma.NearTransport
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- The exact live state along an empty outer transport. Every stock
object and the goal remains identical throughout this model. -/
structure OuterLive {n : Nat} (D : TimerCutData n) (s : Game.State) where
  p : Nat
  h : Nat
  a : Nat
  ah : Nat
  exactBoard : s=timerBoard n D.get p (timerCarry p h a ah) D.goal
  carrier : Carrier (timerInitialGeometry n) s p h a ah
  free : CarryFree (fixedObjects n D.get D.goal) p a

theorem OuterLive.pBound {n : Nat} {D : TimerCutData n} {s : Game.State} (L : OuterLive D s) :
    L.p<(pFrames n).size := by
  have H:=L.carrier.pBound
  have he:=congrArg (fun x : Game.State=>x.cells.size) L.exactBoard
  change s.cells.size = (timerBoard n D.get L.p (timerCarry L.p L.h L.a L.ah) D.goal).cells.size at he
  rw [he,timerBoard_size,periodic_rows_size] at H
  exact H

theorem OuterLive.canonicalCarrier {n : Nat} {D : TimerCutData n} {s : Game.State}
    (L : OuterLive D s) : Carrier (timerInitialGeometry n)
      (timerBoard n D.get L.p (timerCarry L.p L.h L.a L.ah) D.goal)
      L.p L.h L.a L.ah :=
  Eq.mp (congrArg (fun x => Carrier (timerInitialGeometry n) x L.p L.h L.a L.ah) L.exactBoard) L.carrier

theorem OuterLive.stutter {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    {D : TimerCutData n} {s : Game.State} (L : OuterLive D s)
    (h : U.ports[D.networkRoot]! = 4*L.p+L.h) : s=D.phys := by
  have hd:=D.real_port_pose hn hU
  have hh : compactHeading n D.l D.b D.c.p D.c.h<4 := inverseGauge_lt _ _ _
  change U.ports[D.networkRoot]! = 4*compactIndex n D.l D.b D.c.p+
    compactHeading n D.l D.b D.c.p D.c.h at hd
  have hp : L.p=compactIndex n D.l D.b D.c.p ∧ L.h=compactHeading n D.l D.b D.c.p D.c.h := by
    have:=L.carrier.headingBound
    omega
  rw [L.exactBoard]
  exact D.samePose hn rfl hp L.canonicalCarrier

/-- The terminal result of a visit. A return to precisely the initial
physical state is projected to the empty abstract path. -/
def OuterResult {n : Nat} (D : TimerCutData n) (U : Network) (t : Game.State) (k : Nat) : Prop :=
  (∃ E : TimerCutData n,t=E.phys ∧ E.abs=D.abs) ∨
  (∃ E : TimerCutData n,t=E.phys ∧ stockLabels n E.get=stockLabels n D.get ∧
    ∃ j,j≤k ∧ FastDistances.Walk (next U D.networkRoot) (special U) U.ports[E.networkRoot]! j) ∨
  (t.status=1 ∧ ∃ j,j≤k ∧ FastDistances.Walk (next U D.networkRoot) (special U) (win U) j)

theorem OuterResult.weaken {n : Nat} {D : TimerCutData n} {U : Network}
    {t : Game.State} {i k : Nat} (h : OuterResult D U t i) (hik : i≤k) : OuterResult D U t k := by
  rcases h with h|h|h
  · exact Or.inl h
  · obtain ⟨E,hE,hs,j,hj,w⟩:=h
    exact Or.inr (Or.inl ⟨E,hE,hs,j,Nat.le_trans hj hik,w⟩)
  · obtain ⟨h,j,hj,w⟩:=h
    exact Or.inr (Or.inr ⟨h,j,Nat.le_trans hj hik,w⟩)

theorem OuterLive.endResult {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hc : checkReference T=true) (hs : singleReferenceChecked=true)
    {s : Game.State} (L : OuterLive D s) {i : Nat}
    (hcut : globalCut n s) (w : FastDistances.Walk (next U D.networkRoot) (special U) (4*L.p+L.h) i) :
    OuterResult D U s i := by
  have hl := hcut.resolve_right (by rw [L.carrier.status];decide)
  have C := L.canonicalCarrier
  have H := Eq.mp (congrArg (fun x => globalLiveCut n x=true) L.exactBoard) hl
  obtain ⟨E,hE,hstock,he⟩:=D.outer_reached_cut hn hT hU hc hs C H w
  change U.ports[E.networkRoot]! = 4*L.p+L.h at he
  exact Or.inr (Or.inl ⟨E,L.exactBoard.trans hE,hstock,i,by omega,by rwa [he]⟩)

def OuterLive.initial {n : Nat} (D : TimerCutData n) (hn : 3≤n) : OuterLive D D.phys :=
  ⟨_,_,_,_,D.phys_canonical,D.carrierActual hn,D.carryFree hn⟩

theorem OuterLive.caseStep {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {s t : Game.State} (L : OuterLive D s) (d : Fin 4)
    (H : WorldActionCase n (localBase (periodicAtlas n) L.p L.h) d)
    (ht : transition (timerInitialGeometry n) s d.val=.ok (some t))
    (hu : t.status=0∨t.status=1) :
    (∃ K : OuterLive D t, poseStep (timerInitialGeometry n) L.p L.h d.val=some (K.p,K.h)) ∨
      (t.status=1 ∧ ∃ td,step (timerInitialGeometry n) L.p ((L.h+d.val)%4)=some (D.e,td)) := by
  have C:=L.canonicalCarrier
  obtain ⟨hG,hD,P⟩:=localBase_pose C.stepAhead -- checks exact local periodic frame
  have ht' := Eq.mp (congrArg (fun x => transition (timerInitialGeometry n) x d.val=.ok (some t)) L.exactBoard) ht
  rcases outer_actual_step hn D.hvalid D.hgoal L.free C (timer_laws_all hn) hG hD P d H ht' hu with h|h
  · obtain ⟨q,nh,b,bh,hp,hb,C,hfree⟩:=h
    exact Or.inl ⟨⟨q,nh,b,bh,hb,C,hfree⟩,hp⟩
  · exact Or.inr h

end HyperbolicBugma.GlobalTransport
