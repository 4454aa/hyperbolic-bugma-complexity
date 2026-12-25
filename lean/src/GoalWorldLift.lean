import GoalWorldSound
import TimerWorldClear
import TimerActionLift
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.LockCheck
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalTransport HyperbolicBugma.GramInverse
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierProjection
open HyperbolicBugma.StraightFrames HyperbolicBugma.Segments
set_option maxHeartbeats 1000000
attribute [local irreducible] timerBoard timerInitialGeometry periodicAtlas pFrames

/-- A complete world word certificate gives an actual winning original
transition path at every timer length, for arbitrary valid stock seeds.
No relaxed win edge is used: the final move invokes timerBoard_goal_win. -/
theorem goal_world_word_lift {n p h a ah e eh v vh : Nat} {get : Nat→Seed} {F : Frame}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (L : StepLaws (timerInitialGeometry n))
    (hf : gramValid F=true) (ho : det F=Phi.one) (P : FramePose n F p h)
    (hfree : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n) (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    {ds : List Nat} (H : goalWorldWord F ds=true) :
    ∃ t,HyperbolicBugma.Segments.Path (actualAction (timerInitialGeometry n))
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) t ds.length ∧ t.status=1 := by
  induction ds generalizing F p h a ah with
  | nil=>simp [goalWorldWord] at H
  | cons d ds ih=>
    cases ds with
    | nil=>
      simp only [goalWorldWord,List.isEmpty_nil,if_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
      let D : Fin 4:=⟨d,H.1⟩
      have hmem : (nextFrame F D.val).c0∈periodicMap n := by
        rw [show (nextFrame F D.val).c0=goalCells[0]! from H.2]
        exact (first_zone goal_first_zone).mpr goal_first_check.1
      obtain ⟨q,qh,Q⟩:=framePose_exists (nextFrame_gram F D hf) (nextFrame_det F D ho) hmem
      have heq : q=e := array_center_inj (pFrames_nodup n) Q.1 hG.1 ((framePose_center Q).trans (H.2.trans hG.2.2.2.2.1.symm))
      subst q
      obtain ⟨td,ht,_⟩:=framePose_step P D Q
      obtain ⟨t,ht',hwin,_⟩:=timerBoard_goal_win hg hG hfree C H.1 ht
      exact ⟨t,HyperbolicBugma.Segments.Path.cons ⟨d,H.1,ht'⟩ (HyperbolicBugma.Segments.Path.nil _),hwin⟩
    | cons u us=>
      simp only [goalWorldWord,List.isEmpty_cons,Bool.false_eq_true,if_false,Bool.and_eq_true] at H
      have hd : d<4 := by
        have h:=H.1.1
        simp only [actionWorldSafe,Bool.and_eq_true,decide_eq_true_eq] at h
        exact h.1
      let D : Fin 4:=⟨d,hd⟩
      have Hs : actionWorldSafe F D.val=true:=H.1.1
      have Ho : actionWorldOpen F D.val=true:=H.1.2
      have HF := worldOpen_sound (n:=n) Hs Ho
      have hgA:=nextFrame_gram F (0:Fin 4) hf
      have hdA:=nextFrame_det F (0:Fin 4) ho
      have hgQ:=nextFrame_gram F D hf
      have hdQ:=nextFrame_det F D ho
      obtain ⟨a',ah',A0⟩:=framePose_exists hgA hdA (HF _ (by simp))
      obtain ⟨q,qh,Q⟩:=framePose_exists hgQ hdQ (HF _ (by simp))
      obtain ⟨b,bh,B⟩:=framePose_exists (nextFrame_gram _ (0:Fin 4) hgQ) (nextFrame_det _ (0:Fin 4) hdQ) (HF _ (by simp))
      have hclear:=world_first_clear hn hg hG hf ho P D (worldSafe_sound Hs)
      have hstep : poseStep (timerInitialGeometry n) p h D.val=some (q,qh) := by
        by_cases hodd : D.val%2=1
        · exact framePose_lateral_fast P A0 D hodd Q B (worldSide_sound Hs Ho hodd)
        · exact framePose_axial_fast P A0 D hodd Q B
      obtain ⟨b',bh',ht,C',Hfree'⟩:=timerBoard_action_lift hg hG hfree C L hd hclear hstep
      obtain ⟨t,hPath,hwin⟩:=ih hgQ hdQ Q Hfree' C' H.2
      exact ⟨t,HyperbolicBugma.Segments.Path.cons ⟨d,hd,ht⟩ hPath,hwin⟩
end HyperbolicBugma.GoalSpur
