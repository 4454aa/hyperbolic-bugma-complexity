import DirectionalScan
import GuardedScanSound
import GuardedStack
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.ScanFrame
open HyperbolicBugma.PushFrame (heading)
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame

theorem directionScan_old {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    {fuel p h : Nat} {color : Option Nat} (hc : directionScanCheck D R g s fuel p h color=true) :
    scanCheck R g s fuel p h color=true := by
  induction fuel generalizing p h color with
  | zero=>simp [directionScanCheck] at hc
  | succ fuel ih =>
    simp only [directionScanCheck,Bool.and_eq_true] at hc
    simp only [scanCheck,Bool.and_eq_true]
    refine ⟨⟨hc.1.1.1,hc.1.2⟩,?_⟩
    cases he : step g p h with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,th⟩
      simp only [he,Bool.and_eq_true] at hc
      simp only [Bool.and_eq_true]
      refine ⟨hc.2.1,?_⟩
      split
      · rfl
      · rename_i hh
        simp only [hh,Bool.false_eq_true,if_false] at hc
        exact ih hc.2.2

theorem directionTopScan_old {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    {p : Nat} (hc : directionTopScanCheck D R g s p=true) :
    topScanCheck R g s p=true := by
  simp only [directionTopScanCheck,Bool.and_eq_true] at hc
  simp only [topScanCheck,Bool.and_eq_true]
  refine ⟨hc.1,?_⟩
  split
  · rename_i hh
    simp only [hh,if_true] at hc
    exact directionScan_old hc.2
  · rfl

theorem directionScan_checked_heading {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {p : Nat} (hr : directionTopScanCheck D R g s p=true) (hs : g.rows.size≤g'.rows.size) :
    scan g' t (f p)=relabelHearts f (heading (fun _=>0)) (scan g s p) := by
  rw [directionScan_checked hm hstep hr hs,flatRelabel_eq (fun z hz=>
    (top_support (directionTopScan_old hr) z hz).2)]

theorem damage_checkedD {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    (hf : ∀ x y,f x=f y→x=y)
    {p : Nat} (hr : directionTopScanCheck D R g s p=true) (hs : g.rows.size≤g'.rows.size)
    (hp : R s.player=true) :
    related (fun q=>R q=true) f (fun _=>0) (damage g s p) (damage g' t (f p)) := by
  have hOld:=directionTopScan_old hr
  have hq : R p=true := by
    simp only [topScanCheck,Bool.and_eq_true] at hOld
    exact hOld.1.1
  exact damage_commutes hm (fun _ _ he=>hf _ _ he) hq hp
    (fun z hz=>(top_support hOld z hz).1) (directionScan_checked_heading hm hstep hr hs)

theorem stack_checkedD {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    {p : Nat} (h : directionTopScanCheck D R g s p=true) :
    ∀ z∈scan g s p,z.2.1<4 ∧ z.2.2≠0 :=
  stack_checked (directionTopScan_old h)

end HyperbolicBugma.GuardedScan
