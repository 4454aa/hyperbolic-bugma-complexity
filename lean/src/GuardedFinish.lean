import GuardedScanSound
import FinishFrame
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.FinishFrame HyperbolicBugma.ScanFrame

theorem positive_enemy_count (s : State) (h : ∃ q∈allIndices s,enemy s.cells[q]!.id=true) :
    ((allIndices s).filter (fun q=>enemy s.cells[q]!.id)).length≠0 := by
  obtain ⟨q,hq,he⟩:=h
  have hh : q∈((allIndices s).filter (fun q=>enemy s.cells[q]!.id)) := List.mem_filter.mpr ⟨hq,he⟩
  intro hn
  rw [List.length_eq_zero_iff.mp hn] at hh
  contradiction

/-- Global settlement outside a visited module is a read-only invariant:
all enemies are supported and at least one is present in each board.
The actual player scan is handled by the local consumed-read checker. -/
theorem finish_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    (hf : ∀ x y,f x=f y→x=y)
    (hs : g.rows.size≤g'.rows.size)
    (hc : topScanCheck R g s s.player=true)
    (hSupport : allSupported g s (allIndices s))
    (hSupport' : allSupported g' t (allIndices t))
    (he : ∃ q∈allIndices s,enemy s.cells[q]!.id=true)
    (he' : ∃ q∈allIndices t,enemy t.cells[q]!.id=true) :
    related (fun q=>R q=true) f (fun _=>0) (finish g s) (finish g' t) := by
  have hScan := scan_checked hm hstep hc hs
  simp only [topScanCheck,Bool.and_eq_true] at hc
  have hp:=hc.1.1
  have hSame:=same_entity hm hp hc.1.2
  have hcount:=positive_enemy_count s he
  have hcount':=positive_enemy_count t he'
  rw [finish_supported g s hSupport,finish_supported g' t hSupport',hm.2.1,hSame,hScan]
  have hEmpty : (flatRelabel f (scan g s s.player)).isEmpty=(scan g s s.player).isEmpty := by
    unfold flatRelabel relabelHearts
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
