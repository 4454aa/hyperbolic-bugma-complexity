import GuardedGroup
import GuardedScanSound
import CarryFrame
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame

def completeRead (R : Nat→Bool) (g : Geometry) (a b bh id : Nat)
    (r : CarryAcc) (es : List Event) : Bool :=
  R a && R b && groupsAllRead R g a (eventGroups es) ⟨none,[],[],r.snd⟩ &&
  match sweepApply g r.snd a b es with
  | none=>true
  | some (trial,_)=>let s:=clear (write trial b id bh) a
                   topScanCheck R g s s.player

/-- A finished carry uses exactly the actual checked group loop and one
post-trial player scan. No global hypotheses on arbitrary substates. -/
theorem complete_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    {stack stack' : List (Nat×Nat×Nat)} {a b bh id k : Nat} {r u : CarryAcc}
    {es : List Event} (hf : ∀ x y,f x=f y→x=y)
    (hstep : StepMatch (fun q=>R q=true) f g g') (hsz : g.rows.size≤g'.rows.size)
    (hm : carryAccRel (fun q=>R q=true) f (fun _=>0) r u)
    (hlen : stack'.length=stack.length)
    (hc : completeRead R g a b bh id r es=true) :
    carryStepRel (fun q=>R q=true) f (fun _=>0) (carryComplete g stack k r a b bh id es)
      (carryComplete g' stack' k u (f a) (f b) (heading (fun _=>0) b bh) id (es.map (mapEvent f (fun _=>0)))) := by
  simp only [completeRead,Bool.and_eq_true] at hc
  have hs := sweep_checked hf hstep hsz hm.1 hc.1.1.2 hc.1.2
  have hinj : injectOn (fun q=>R q=true) f := by intro x y hx hy hxy; exact hf x y hxy
  unfold carryComplete
  cases h1 : sweepApply g r.snd a b es with
  | none =>
    cases h2 : sweepApply g' u.snd (f a) (f b) (es.map (mapEvent f (fun _=>0))) with
    | none => exact hm
    | some z => simp [h1,h2,groupRelated] at hs
  | some z =>
    rcases z with ⟨s,ms⟩
    cases h2 : sweepApply g' u.snd (f a) (f b) (es.map (mapEvent f (fun _=>0))) with
    | none => simp [h1,h2,groupRelated] at hs
    | some z =>
      rcases z with ⟨t,ns⟩
      have hh : related (fun q=>R q=true) f (fun _=>0) s t ∧ ns=ms.map f := by simpa [h1,h2,groupRelated] using hs
      have hnew := related_clear (related_write hh.1 hinj (id:=id) (h:=bh) hc.1.1.2) hinj hc.1.1.1
      have hscanCheck : topScanCheck R g (clear (write s b id bh) a) (clear (write s b id bh) a).player=true := by simpa [h1] using hc.2
      have hscan := scan_checked hnew hstep hscanCheck hsz
      have hslen := congrArg List.length hscan
      rw [← hnew.2.1] at hslen
      simp only [flatRelabel,HyperbolicBugma.ScanFrame.relabelHearts,List.length_map] at hslen
      simp only [hlen,hslen]
      have hout : carryAccRel (fun q=>R q=true) f (fun _=>0) ⟨r.fst++ms,clear (write s b id bh) a⟩
          ⟨u.fst++ns,clear (write t (f b) id (heading (fun _=>0) b bh)) (f a)⟩ :=
        ⟨hnew, by simp [hm.2,hh.2,List.map_append]⟩
      split <;> exact hout

end HyperbolicBugma.ReadAudit
