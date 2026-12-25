import DirectionalTail
import DirectionalPush
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.PushFrame HyperbolicBugma.ScanFrame HyperbolicBugma.SweepFrame

def SweepMatch (Q : Nat→Nat→Nat→Nat→Bool) (f : Nat→Nat) (g g' : Geometry) : Prop :=
  ∀ p port h k,Q p port h k=true →
    g'.sweep (f p) port h k=(g.sweep p port h k).map (List.map (mapEvent f (fun _=>0)))

theorem beginPush_keeps_player {g : Geometry} {s a : State} {q td : Nat}
    (h : beginPush g s q td=some a) : a.player=s.player := by
  unfold beginPush at h
  by_cases hh : heart s.cells[q]!.id=true
  · simp only [hh,if_true] at h
    cases hp : pushPlan g s q td with
    | none=>simp [hp] at h
    | some ms=>
      simp [hp] at h
      subst a
      exact fold_player s ms.reverse
  · have hf : heart s.cells[q]!.id=false := by cases he : heart s.cells[q]!.id <;> simp_all
    simp [hf] at h
    subst a
    rfl

/-- The entire real Game.transition commutes once the actual finite
    consumed direction/sweep checker succeeds. The only separate
    target-state obligation is the dormant supported-enemy invariant
    at the actual final settlement. -/
theorem action_checkedD {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    (hSweep : SweepMatch Q f g g')
    (hsz : g.rows.size≤g'.rows.size)
    {d : Nat} (hd : d<4) (hstatus : s.status=0)
    (hplayer : s.cells[s.player]!.id=1)
    (hr : actionReadsD D Q R g s d=true)
    (htarget : ∀ q td,step g s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)→
      ∀ a b, beginPush g s q td=some a→
        beginPush g' t (f q) (heading (fun _=>0) q td)=some b→
        tailFinishTarget f g' s.player s.cells[s.player]!.h q td d (scan g s s.player) a b) :
    transitionResultRel (fun q=>R q=true) f (fun _=>0)
      (transition g s d) (transition g' t d) := by
  simp only [actionReadsD,hstatus,bne_self_eq_false,Bool.false_or,show ¬d≥4 by omega,
    decide_false,Bool.false_eq_true,if_false,Bool.and_eq_true] at hr
  have hp : R s.player=true := by
    have hh:=hr.1.1
    simp only [directionTopScanCheck,Bool.and_eq_true] at hh
    exact hh.1.1
  have hh : s.cells[s.player]!.h<4 := by
    have hh:=hr.1.1
    simp only [directionTopScanCheck,Bool.and_eq_true,canonical,decide_eq_true_eq] at hh
    exact hh.1.2.1
  have hh0 : heading (fun _=>0) s.player s.cells[s.player]!.h=s.cells[s.player]!.h := by
    simp [heading,Nat.mod_eq_of_lt hh]
  refine transition_local hf hm hp hplayer ?_ (directionScan_checked_heading hm hstep hr.1.1 hsz) ?_
  · have hdir := hstep s.player ((s.cells[s.player]!.h+d)%4) hp hr.1.2 (by omega)
    rw [hh0,hdir]
    cases he : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,th⟩
      have ht:=step_heading_lt he
      simp [heading,Nat.mod_eq_of_lt ht]
  · intro q td he
    have ht:=step_heading_lt he
    have hdread:=hr.2
    simp only [he,Bool.and_eq_true] at hdread
    have hq : R q=true := read_root (pushReadD_old hdread.1)
    have hpush := push_checkedD hf hm hstep hdread.1 hsz
    have hpaths : ∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1=true ∧ R m.2.1=true :=
      fun ms hs=>push_plan_support (pushReadD_old hdread.1) hs
    refine ⟨hq,ht,hpush,hpaths,?_⟩
    intro a b ha hb
    have hrel:=beginPush_commutes hf hm hq hpush hpaths
    rw [ha,hb] at hrel
    have hre : related (fun q=>R q=true) f (fun _=>0) a b := hrel
    have hc : tailReadD D Q R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a=true := by
      simpa [ha] using hdread.2
    have hSweep' : ∀ k,Q s.player ((s.cells[s.player]!.h+d)%4) s.cells[s.player]!.h (k+1)=true →
        g'.sweep (f s.player) ((heading (fun _=>0) s.player s.cells[s.player]!.h+d)%4)
           (heading (fun _=>0) s.player s.cells[s.player]!.h) (k+1)=
          (g.sweep s.player ((s.cells[s.player]!.h+d)%4) s.cells[s.player]!.h (k+1)).map
            (List.map (mapEvent f (fun _=>0))) := by
      intro k hk
      rw [hh0]
      exact hSweep _ _ _ _ hk
    exact tail_checkedD hf hstep hsz hre hp hq (beginPush_keeps_player ha) (stack_checkedD hr.1.1)
      hc (htarget q td he a b ha hb) hSweep'

end HyperbolicBugma.ReadAudit
