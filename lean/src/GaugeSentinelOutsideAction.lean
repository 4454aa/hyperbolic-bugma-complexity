import GaugeTailOutsideFinal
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
theorem actionOutside_checkedSentinel {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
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
    ∀ z,transition g' t d=.ok (some z)→Outside (imageRegion R f) t z := by
  intro z hresult
  simp only [actionReadsD,hstatus,bne_self_eq_false,Bool.false_or,show ¬d≥4 by omega,
    decide_false,Bool.false_eq_true,if_false,Bool.and_eq_true] at hr
  have hp : R s.player=true := by
    have hh:=hr.1.1
    simp only [directionTopScanCheck,Bool.and_eq_true] at hh
    exact hh.1.1
  have hrot : (heading off s.player s.cells[s.player]!.h+d)%4=
      heading off s.player ((s.cells[s.player]!.h+d)%4) := by unfold heading; omega
  have hhead : t.cells[f s.player]!.h=heading off s.player s.cells[s.player]!.h :=
    related_heading_nonempty hm hp (by rw [hplayer]; decide)
  rw [transition_mod] at hresult
  unfold transitionMod at hresult
  rw [hm.2.1,hm.2.2,hhead,hrot] at hresult
  simp only [hstatus,bne_self_eq_false,Bool.false_or,show ¬d≥4 by omega,decide_false,Bool.false_eq_true,if_false] at hresult
  rw [hstep s.player ((s.cells[s.player]!.h+d)%4) hp hr.1.2 (by omega)] at hresult
  cases heq : step g s.player ((s.cells[s.player]!.h+d)%4) with
  | none=>simp [heq] at hresult
  | some w=>
    rcases w with ⟨q,td⟩
    rw [heq] at hresult
    change (match beginPush g' t (f q) (heading off q td) with
      | none=>Except.ok none
      | some b=>afterPush g' (f s.player) (heading off s.player s.cells[s.player]!.h)
          (f q) (heading off q td) d (scan g' t (f s.player)) b)=Except.ok (some z) at hresult
    have hdread:=hr.2
    simp only [heq,Bool.and_eq_true] at hdread
    have hq : R q=true := read_root (pushReadD_old hdread.1)
    have hpush := push_checkedOff hf hm hstep hdread.1 hsz
    have hpaths : ∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1=true ∧ R m.2.1=true :=
      fun ms hs=>push_plan_support (pushReadD_old hdread.1) hs
    have hrel:=beginPush_commutes hf hm hq hpush hpaths
    cases hb : beginPush g' t (f q) (heading off q td) with
    | none=>simp [hb] at hresult
    | some b=>
      cases ha : beginPush g s q td with
      | none=>simp [ha,hb,initialPushRel] at hrel
      | some a=>
        try simp only [hb] at hresult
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
        have hready:=tailFinishTarget_ready hf hstep hsz hre hp hq (stack_checkedD hr.1.1) hax' hc
          (hno q td heq a ha) hSweep' hinit he hv hout
        have hscan:=directionScan_off hm hstep hr.1.1 hsz
        rw [hscan] at hresult
        have hfinal:=tailOutside_final hf hstep hsz hre hp hq hd (step_heading_lt heq) (stack_checkedD hr.1.1) hax' hc
          (hno q td heq a ha).1 hready hSweep' hresult
        exact OutsideBasic.trans hout hfinal
end HyperbolicBugma.ReadAudit
