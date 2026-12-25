import TimerActionLift
import ActionProjectCore

namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
set_option maxHeartbeats 1000000

/-- Each useful selected action in a clean halo has a genuine live pose
edge and the exact canonical successor, preserving all dormant stock. -/
theorem timerBoard_action_project {n p h a ah e eh v vh d : Nat}
    {get : Nat→Seed} {t : State} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (L : StepLaws (timerInitialGeometry n)) (hd : d<4)
    (hclear : ∀ j∈actionFootprint (timerInitialGeometry n) p h d,
      clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j)
    (ht : transition (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) d=.ok (some t))
    (hu : t.status=0 ∨ t.status=1) :
    ∃ q nh b bh,poseStep (timerInitialGeometry n) p h d=some (q,nh) ∧
      t=timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh) ∧
      Carrier (timerInitialGeometry n) t q nh b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) q b := by
  cases hp : poseStep (timerInitialGeometry n) p h d with
  | none=>
    obtain ⟨a',ah',C',G,hsz,hrest⟩:=timerBoard_clean_carrier hg hG hf C
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (C.stepAhead.symm.trans C'.stepAhead))
    have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
    have HG:=action_halo_graph L C.headingBound C.stepAhead hd hclear
    have H:=action_halo_none_notUseful HG HB G C hd hp ht
    exact False.elim (hu.elim H.1 H.2)
  | some z=>
    obtain ⟨q,nh⟩:=z
    obtain ⟨b,bh,hT,C',hf'⟩:=timerBoard_action_lift hg hG hf C L hd hclear hp
    have he:=Option.some.inj (Except.ok.inj (ht.symm.trans hT))
    exact ⟨q,nh,b,bh,rfl,he,he.symm ▸ C',hf'⟩
end HyperbolicBugma.GlobalTransport
