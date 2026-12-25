import GaugeOutsideSweep
import GaugeCarryComplete
import OutsideCarry
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep

theorem completeOutside_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {stack' : List (Nat×Nat×Nat)} {a b bh id k : Nat} {r u : CarryAcc} {es : List Event}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g') (hsz : g.rows.size≤g'.rows.size)
    (hm : carryAccRel (fun q=>R q=true) f off r u)
    (hc : completeReadD D R g a b bh id r es=true)
    {v : ForInStep CarryAcc}
    (he : carryComplete g' stack' k u (f a) (f b) (heading off b bh) id (es.map (mapEvent f off))=.ok v) :
    StableOutside (imageRegion R f) u.snd (HyperbolicBugma.OutsideCarry.stepAcc v).snd := by
  simp only [completeReadD,Bool.and_eq_true] at hc
  unfold carryComplete at he
  cases hs : sweepApply g' u.snd (f a) (f b) (es.map (mapEvent f off)) with
  | none=>
    simp only [hs,Except.ok.injEq] at he
    subst v
    exact stable_refl _ _
  | some z=>
    rcases z with ⟨trial,pushed⟩
    have hsw:=sweepOutside_checkedOff hf hstep hsz hm.1 hc.1.2 hs
    have hw : StableOutside (imageRegion R f) trial (write trial (f b) id (heading off b bh)) :=
      ⟨write_preserves (image_mem hc.1.1.2),rfl⟩
    have hcl : StableOutside (imageRegion R f) (write trial (f b) id (heading off b bh))
        (clear (write trial (f b) id (heading off b bh)) (f a)) :=
      ⟨clear_preserves (image_mem hc.1.1.1),rfl⟩
    have hfinal:=stable_trans hsw (stable_trans hw hcl)
    simp only [hs] at he
    split at he <;> (simp only [Except.ok.injEq] at he; subst v; exact hfinal)
end HyperbolicBugma.ReadAudit
