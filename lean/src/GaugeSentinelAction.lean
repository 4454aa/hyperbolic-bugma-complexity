import GaugeOutsideTail
import GaugeOutsideBegin
import GaugeAction
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep HyperbolicBugma.RemoteSettlement

/-- Complete actual raw transition simulation in a board whose single
enemy and supporting heart are remote from the active local lock.
All source actions are the original executable transition; no ideal
macro action or globally assumed preservation is used. -/
theorem action_checkedSentinel {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g g' : Geometry} {f off : Nat→Nat} {s t : State} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hSweep : SweepMatchOff Q f off g g')
    (hsz : g.rows.size≤g'.rows.size)
    {d : Nat} (hd : d<4) (hstatus : s.status=0) (hplayer : s.cells[s.player]!.id=1)
    (hax : axialActionCheck g s d=true) (hr : actionReadsD D Q R g s d=true)
    (hno : ∀ q td,step g s.player ((s.cells[s.player]!.h+d)%4)=some (q,td) →
      ∀ a,beginPush g s q td=some a→tailNoEnemy R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a)
    (hinit : Sentinel g' t e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v) :
    transitionResultRel (fun q=>R q=true) f off (transition g s d) (transition g' t d) := by
  apply action_checkedOff hf hm hstep hSweep hsz hd hstatus hplayer hax hr
  intro q td heq a b ha hb
  simp only [actionReadsD,hstatus,bne_self_eq_false,Bool.false_or,show ¬d≥4 by omega,
    decide_false,Bool.false_eq_true,if_false,Bool.and_eq_true] at hr
  have hp : R s.player=true := by
    have hh:=hr.1.1
    simp only [directionTopScanCheck,Bool.and_eq_true] at hh
    exact hh.1.1
  have hrot : (heading off s.player s.cells[s.player]!.h+d)%4=
      heading off s.player ((s.cells[s.player]!.h+d)%4) := by unfold heading; omega
  have hdread:=hr.2
  simp only [heq,Bool.and_eq_true] at hdread
  have hq : R q=true := read_root (pushReadD_old hdread.1)
  have hpush := push_checkedOff hf hm hstep hdread.1 hsz
  have hpaths : ∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1=true ∧ R m.2.1=true :=
    fun ms hs=>push_plan_support (pushReadD_old hdread.1) hs
  have hrel:=beginPush_commutes hf hm hq hpush hpaths
  rw [ha,hb] at hrel
  have hre : related (fun q=>R q=true) f off a b := hrel
  have hc : tailReadD D Q R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a=true := by
    simpa [ha] using hdread.2
  have hSweep' : ∀ k,Q s.player ((s.cells[s.player]!.h+d)%4) s.cells[s.player]!.h (k+1)=true →
      g'.sweep (f s.player) ((heading off s.player s.cells[s.player]!.h+d)%4)
         (heading off s.player s.cells[s.player]!.h) (k+1)=
        (g.sweep s.player ((s.cells[s.player]!.h+d)%4) s.cells[s.player]!.h (k+1)).map
          (List.map (mapEvent f off)) := by
    intro k hk
    rw [hrot]
    exact hSweep _ _ _ _ hk
  have hax' : axialTailCheck g s.player s.cells[s.player]!.h q td d (scan g s s.player) a=true := by
    by_cases hd2 : d=2
    · subst d; simpa [axialActionCheck,hstatus,heq,ha] using hax
    · simp [axialTailCheck,hd2]
  have hout := beginPushOutside_checkedOff hf hm hstep hsz hdread.1 hb
  exact tailFinishTarget_ready hf hstep hsz hre hp hq (stack_checkedD hr.1.1) hax' hc
    (hno q td heq a ha) hSweep' hinit he hv hout
end HyperbolicBugma.ReadAudit
