import GaugeScan
import DirectionalFinish
import GuardedTail
import DirectionalReadAudit
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.FinishFrame HyperbolicBugma.ScanFrame HyperbolicBugma.PushFrame

theorem finish_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f off : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hf : ∀ x y,f x=f y→x=y)
    (hs : g.rows.size≤g'.rows.size)
    (hc : directionTopScanCheck D R g s s.player=true)
    (hSupport : allSupported g s (allIndices s))
    (hSupport' : allSupported g' t (allIndices t))
    (he : ∃ q∈allIndices s,enemy s.cells[q]!.id=true)
    (he' : ∃ q∈allIndices t,enemy t.cells[q]!.id=true) :
    related (fun q=>R q=true) f off (finish g s) (finish g' t) := by
  have hScan := directionScan_off hm hstep hc hs
  simp only [directionTopScanCheck,Bool.and_eq_true] at hc
  have hp:=hc.1.1
  have hId:=related_id hm hp
  have hcount:=positive_enemy_count s he
  have hcount':=positive_enemy_count t he'
  rw [finish_supported g s hSupport,finish_supported g' t hSupport',hm.2.1,hId,hScan]
  have hEmpty : (relabelHearts f (heading off) (scan g s s.player)).isEmpty=(scan g s s.player).isEmpty := by
    unfold relabelHearts
    cases scan g s s.player <;> rfl
  simp only [hEmpty,beq_iff_eq,hcount,hcount',if_false]
  by_cases hpid : s.cells[s.player]!.id=1
  · simp only [hpid,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,if_false]
    split
    · simpa [hm.2.1,clear,write] using related_status (related_clear hm (fun _ _ h=>hf _ _ h) hp) 2
    · exact hm
  · have hne : (s.cells[s.player]!.id != 1)=true := bne_iff_ne.mpr hpid
    simp only [hne,if_true]
    simpa [hm.2.1] using related_status hm 2

end HyperbolicBugma.GuardedScan

namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.DamageFrame

theorem finishReadD_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f off : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hf : ∀ x y,f x=f y→x=y)
    (hsz : g.rows.size≤g'.rows.size)
    (hc : finishReadD D R g s=true) (ht : FinishReady g' t) :
    related (fun q=>R q=true) f off (finish g s) (finish g' t) := by
  simp only [finishReadD,Bool.and_eq_true] at hc
  have hOld : finishReadStrong R g s=true := by
    simp [finishReadStrong,directionTopScan_old hc.1.1,hc.1.2,hc.2]
  have hr:=ready_checked hOld
  exact finish_checkedOff hm hstep hf hsz hc.1.1 hr.1 ht.1 hr.2 ht.2

end HyperbolicBugma.ReadAudit
