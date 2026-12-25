import GoalWorldLift
import ActualTimerBounds
import CutCarrierTransport
import TimerPoseIdentify
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.Segments HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.GoalSpur HyperbolicBugma.RoomTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames cuts lockRows seeds clean

theorem normal_attack_of_laws {n : Nat} (hn : 3≤n) (L : StepLaws (timerInitialGeometry n)) :
    NormalAttackLift n := by
  intro d hclean hrev habs
  have hp:d.abs.port=5:=by rw [habs];rfl
  have hp':8*d.l+4*d.b+d.j=5:=hp
  have hl:d.l=0:=by omega
  have hb:d.b=1:=by have:=d.hb;have:=d.hj;omega
  have hj:d.j=1:=by omega
  have hpC := d.player_center hn
  rw [d.phys_canonical,timerBoard_player,hl,hb,hj] at hpC
  have hfront := (carrier_stock_sound d.seed_mem d.hroot)
  obtain ⟨c,hc,_,_,_,hcP,hcH,_,_,_,_,_,_,_⟩:=hfront
  have he:c=d.c:=Option.some.inj (hc.symm.trans d.hc)
  subst c
  have hcP':d.c.p=cuts[d.j]!.p:=by rwa [show d.seed.atPort=d.j from d.hport] at hcP
  have hcH':d.c.h=cuts[d.j]!.h:=by rw [hrev,show d.seed.atPort=d.j from d.hport] at hcH;simpa using hcH
  have hcV : d.c.v=cuts[d.j]!.v := by
    have hstep := (carrier_of_sound d.hc).2.2
    rw [hcP',hcH'] at hstep
    have h : step compactGeometry cuts[d.j]!.p cuts[d.j]!.h=some (cuts[d.j]!.v,cuts[d.j]!.vh):=by
      rw [hj];native_decide
    exact (Prod.mk.inj (Option.some.inj (hstep.symm.trans h))).1
  have hvC := (compact_cut_centers hn d.hl d.hb d.hj).2
  rw [←hcV,hl,hb,hj] at hvC
  have C:=d.carrierActual hn
  have hg:=world_goal_words_verified.1
  have P:FramePose n startFrame (compactIndex n d.l d.b d.c.p)
      (compactHeading n d.l d.b d.c.p d.c.h):=by
    apply framePose_identify hg.1 hg.2 C.stepAhead
    · rw [hl,hb];exact hpC.trans root_geometry.1.symm
    · rw [hl,hb];exact hvC.trans root_geometry.2.1.symm
  rw [d.phys_canonical] at C
  obtain ⟨t,hpath,ht⟩:=goal_world_word_lift hn d.hvalid d.hgoal L hg.1 hg.2 P (d.carryFree hn) C world_goal_words_verified.2.2.1
  change Segments.Path _ (timerBoard n d.get (compactIndex n d.l d.b d.c.p)
    (timerCarry (compactIndex n d.l d.b d.c.p) (compactHeading n d.l d.b d.c.p d.c.h)
      (compactIndex n d.l d.b d.c.v) (compactHeading n d.l d.b d.c.v d.c.vh)) d.goal) t _ at hpath
  rw [←d.phys_canonical] at hpath
  refine ⟨t,normalWinWord.length,ht,hpath,?_⟩
  rw [actual_goal_costs.1]
  decide
end HyperbolicBugma.GlobalTransport
