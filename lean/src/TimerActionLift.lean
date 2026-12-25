import TimerTransportBoard
import ActionHaloGraph
import ActionHalo
import TimerGoalFinish
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
set_option maxHeartbeats 1000000

theorem timerBoard_action_lift {n p h a ah e eh v vh d q nh : Nat}
    {get : Nat→Seed} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (L : StepLaws (timerInitialGeometry n)) (hd : d<4)
    (hclear : ∀ j∈actionFootprint (timerInitialGeometry n) p h d,
      clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j)
    (P : poseStep (timerInitialGeometry n) p h d=some (q,nh)) :
    ∃ b bh,
      transition (timerInitialGeometry n)
        (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) d=.ok
          (some (timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh))) ∧
      Carrier (timerInitialGeometry n)
        (timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh)) q nh b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) q b := by
  let s:=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  have hc:=timerBoard_clean_carrier hg hG hf C
  obtain ⟨a',ah',C',G,hsz,hr⟩:=hc
  have heq:=Prod.mk.inj (Option.some.inj (C.stepAhead.symm.trans C'.stepAhead))
  obtain ⟨rfl,rfl⟩:=heq
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hr
  have HG:=action_halo_graph L C.headingBound C.stepAhead hd hclear
  have hN:=timerBoard_normalized n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  obtain ⟨t,b,bh,ht,hCt,hGt,hszt,hrt,hNt⟩:=action_halo_lift HG HB G C hN hd P
  have Hct : CleanCarrier (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e eh v vh t q nh :=
    ⟨b,bh,hCt,hGt,hszt.trans hsz,fun j hj=>(hrt j (by rwa [hsz])).trans (hr j hj)⟩
  obtain ⟨w,wh,hEq,hCw,hfw⟩:=clean_timerBoard_exact hg Hct hNt
  rw [hEq] at ht hCw
  exact ⟨w,wh,ht,hCw,hfw⟩

end HyperbolicBugma.GlobalTransport
