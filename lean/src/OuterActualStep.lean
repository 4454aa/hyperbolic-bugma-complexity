import OuterStepHelpers
import OuterLiveGeometry
import ActionProject
import ForwardEnemy
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.GoalAttack HyperbolicBugma.RawCarrier HyperbolicBugma.LateralSettlement
set_option maxHeartbeats 2000000

/-- Project one actual useful action selected by a certified geometric
case. The live branch is not merely a player-coordinate relation:
it identifies the complete successor canonical board and exact carrier.
The winning branch is possible only by stepping into the true enemy. -/
theorem outer_actual_step {n p h a ah e eh v vh : Nat} {get : Nat→Seed} {F : Frame} {t : State}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (Hfree : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (L : StepLaws (timerInitialGeometry n)) (hFG : gramValid F=true) (hFD : det F=Phi.one)
    (P : FramePose n F p h) (d : Fin 4) (H : WorldActionCase n F d)
    (ht : transition (timerInitialGeometry n) (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) d.val=.ok (some t))
    (hu : t.status=0 ∨ t.status=1) :
    (∃ q nh b bh,poseStep (timerInitialGeometry n) p h d.val=some (q,nh) ∧
      t=timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh) ∧
      Carrier (timerInitialGeometry n) t q nh b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) q b) ∨
    (t.status=1 ∧ ∃ td,step (timerInitialGeometry n) p ((h+d.val)%4)=some (e,td)) := by
  let g:=timerInitialGeometry n
  let s:=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  obtain ⟨a',ah',C',G,hsz,hrest⟩:=timerBoard_clean_carrier hg hG Hfree C
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (C.stepAhead.symm.trans C'.stepAhead))
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
  have AP:=framePose_actual_forward hFG hFD P C.stepAhead
  have hAG:=nextFrame_gram F (0:Fin 4) hFG
  have hAD:=nextFrame_det F (0:Fin 4) hFD
  have eM : (e,11,eh)∈fixedObjects n get (goalObjects e eh v vh):=by simp [fixedObjects,goalObjects]
  have vM : (v,101,vh)∈fixedObjects n get (goalObjects e eh v vh):=by simp [fixedObjects,goalObjects]
  have hpFar : p≠e ∧ p≠v:=⟨Ne.symm (Hfree _ eM).1,Ne.symm (Hfree _ vM).1⟩
  have haFar : a≠e ∧ a≠v:=⟨Ne.symm (Hfree _ eM).2,Ne.symm (Hfree _ vM).2⟩
  cases H with
  | phantom H=>
    exact False.elim (outer_phantom_impossible P AP C.stepAhead hG.1 hG.2.1
      hG.2.2.2.2.1 hG.2.2.2.2.2.1 hpFar haFar H)
  | missing H=>
    exact False.elim (outer_missing_blocked C P d H ht)
  | attack H=>
    obtain ⟨td,hs⟩:=outer_attack_geometry hFG hFD P d hG.1 hG.2.2.2.2.1 (goal_world_open hG) H
    obtain ⟨t',ht',hw,_⟩:=timerBoard_goal_win hg hG Hfree C d.isLt hs
    have he:=Option.some.inj (Except.ok.inj (ht.symm.trans ht'))
    exact Or.inr ⟨he.symm ▸ hw,td,hs⟩
  | forwardBlocked hd H=>
    have Hd : d=0:=Fin.ext hd
    subst d
    exact False.elim (outer_forward_blocked C G hAG hAD AP hG.1
      hG.2.2.2.2.1 (goal_world_open hG) H ht)
  | noTarget hd hq Hb=>
    exact False.elim (outer_no_target_notUseful C G HB L hFG hFD P d hd hq Hb
      (fun j hj H=>world_slot_clear hn hg hG hj H) hpFar ht hu)
  | forward hd Hmem Hb Hstop=>
    have Hd : d=0:=Fin.ext hd
    subst d
    obtain ⟨b,bh,hs,hpose,hbB,hbFree,hgeom⟩:=
      outer_forward_geometry P AP hAG hAD hG.1 hG.2.2.2.2.1 Hmem Hb Hstop
    have hb := world_slot_clear hn hg hG hbB hbFree
    have hstop : ∀ j jh,step g b bh=some (j,jh)→j=e ∨
        clearRegion g (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j := by
      intro j jh hj
      rcases hgeom j jh hj with H|⟨hJ,H⟩
      · exact Or.inl H
      · exact Or.inr (world_slot_clear hn hg hG hJ H)
    obtain ⟨ht',Ct,htfree⟩:=timerBoard_forward_guarded hg hG Hfree C L hs hb hstop
    have he:=Option.some.inj (Except.ok.inj (ht.symm.trans ht'))
    exact Or.inl ⟨a,ah,b,bh,hpose,he,he.symm ▸ Ct,htfree⟩
  | full H=>
    have hc:=world_clear_general hn hg hG hFG hFD P d H
    exact Or.inl (timerBoard_action_project hg hG Hfree C L d.isLt hc ht hu)
end HyperbolicBugma.GlobalTransport
