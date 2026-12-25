import ForwardEnemyCore
import TimerTransportBoard
import TimerFootprintCore

namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments HyperbolicBugma.RawCarrier
set_option maxHeartbeats 1000000

/-- Safe forward transport, even when the next scan after the new carrier
hits the enemy. This case occurs once in the real terminal corridor. -/
theorem timerBoard_forward_guarded {n p h a ah e eh v vh b bh : Nat} {get : Nat→Seed}
    (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (L : StepLaws (timerInitialGeometry n)) (hs : step (timerInitialGeometry n) a ah=some (b,bh))
    (hb : clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v b)
    (hstop : ∀ j jh,step (timerInitialGeometry n) b bh=some (j,jh)→ j=e ∨
      clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j) :
    transition (timerInitialGeometry n) (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) 0=.ok
      (some (timerBoard n get a (timerCarry a ah b bh) (goalObjects e eh v vh))) ∧
    Carrier (timerInitialGeometry n) (timerBoard n get a (timerCarry a ah b bh) (goalObjects e eh v vh)) a ah b bh ∧
    CarryFree (fixedObjects n get (goalObjects e eh v vh)) a b := by
  let g:=timerInitialGeometry n
  let s:=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  have HC:=timerBoard_clean_carrier hg hG hf C
  obtain ⟨a',ah',C',G,hsz,hr⟩:=HC
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (C.stepAhead.symm.trans C'.stepAhead))
  have heM : (e,11,eh)∈fixedObjects n get (goalObjects e eh v vh):=by simp [fixedObjects,goalObjects]
  have hvM : (v,101,vh)∈fixedObjects n get (goalObjects e eh v vh):=by simp [fixedObjects,goalObjects]
  have hpF : p≠e ∧ p≠v := ⟨Ne.symm (hf _ heM).1,Ne.symm (hf _ hvM).1⟩
  have haF : a≠e ∧ a≠v := ⟨Ne.symm (hf _ heM).2,Ne.symm (hf _ hvM).2⟩
  have Hnorm:=timerBoard_normalized n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hr
  have hbp:=straight_noBack L C.stepAhead hs
  have hba:=Ne.symm (L.noLoop _ _ _ _ hs)
  have hb0:=HB.empty b hb hbp hba
  have hStop : ∀ j jh,step g b bh=some (j,jh)→j<s.cells.size ∧ heart s.cells[j]!.id=false := by
    intro j jh ht
    have hjB : j<s.cells.size := by
      rw [hsz]
      simpa [g,timerInitialGeometry,periodic_rows_size] using (periodic_step_bounds ht).2.2.1
    refine ⟨hjB,?_⟩
    have hja:=straight_noBack L hs ht
    rcases hstop j jh ht with rfl|hc
    · rw [G.enemyCell];rfl
    · by_cases he : j=p
      · subst j;rw [C.hero];rfl
      · rw [HB.empty j hc he hja];rfl
  obtain ⟨ht,Ct,Gt,hszt,hrt,hNt⟩:=forward_nonheart_exact L C G Hnorm hs (HB.bound b hb) hb0 hpF haF (HB.remote b hb) hStop
  let t:=movedHero (movedHeart s a b bh) p a ah
  have hCt : CleanCarrier g (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e eh v vh t a ah :=
    ⟨b,bh,Ct,Gt,hszt.trans hsz,fun j hj=>(hrt j (by rwa [hsz])).trans (hr j hj)⟩
  obtain ⟨z,zh,hEq,hCz,hfz⟩:=clean_timerBoard_exact hg hCt hNt
  have hEq' : z=b ∧ zh=bh:=Prod.mk.inj (Option.some.inj (hCz.stepAhead.symm.trans Ct.stepAhead))
  obtain ⟨heqz,heqzh⟩:=hEq'
  subst z
  subst zh
  change transition g s 0 = .ok (some t) at ht
  change Carrier g t a ah b bh at Ct
  rw [hEq] at ht Ct
  exact ⟨ht,Ct,hfz⟩
end HyperbolicBugma.GlobalTransport
