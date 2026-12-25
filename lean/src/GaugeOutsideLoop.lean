import GaugeOutsideEntry
import GaugeCarryLoop
import LocalExecution
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep

theorem carryLoopOutside_checkedOff {D : Nat→Nat→Bool} {SweepQ : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {p p' port port' h h' d : Nat} {stack : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {ks : List Nat} {r u : CarryAcc}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g') (hsz : g.rows.size≤g'.rows.size)
    (hm : carryAccRel (fun q=>R q=true) f off r u)
    (hk : ∀ k∈ks,k<stack.length)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (htarg : ∀ k∈ks,targets'[k]?=(targets[k]?).map (fun (b,bh)=>(f b,heading off b bh)))
    (hsweep : ∀ k∈ks,SweepQ p port h (k+1)=true→g'.sweep p' port' h' (k+1)=(g.sweep p port h (k+1)).map (List.map (mapEvent f off)))
    (hax : d=2→axialLoopCheck g p port h d stack targets ks r=true)
    (hc : carryReadD D SweepQ R g p port h d stack targets ks r=true) :
    ∀ v,carryLoop g' p' port' h' d (relabelHearts f (heading off) stack) targets' ks u=.ok v →
      StableOutside (imageRegion R f) u.snd v.snd := by
  induction ks generalizing r u with
  | nil => intro v hv; simp [carryLoop] at hv; subst v; exact stable_refl _ _
  | cons k ks ih =>
    have hki:=hk k (by simp)
    generalize he : stack[k] = z
    rcases z with ⟨a,ah,id⟩
    have hget : stack[k]?=some (a,ah,id) := by rw [List.getElem?_eq_getElem hki,he]
    have hzStack:=hstack (a,ah,id) (List.mem_of_getElem? hget)
    have hget' : (relabelHearts f (heading off) stack)[k]?=some (f a,heading off a ah,id) := by
      rw [relabelHearts,List.getElem?_map,hget]
      rfl
    simp only [carryReadD,Bool.and_eq_true] at hc
    have hentry:=entry_checkedOff hf hm hstep hsz hzStack.1 hzStack.2 hget hget'
      (by simp [relabelHearts]) (htarg k (by simp)) (hsweep k (by simp))
      (fun hd=>by have h:=hax hd; simp only [axialLoopCheck,Bool.and_eq_true] at h; simpa [hd] using h.1) hc.1
    intro z hz
    unfold carryLoop at hz
    cases ht : carryEntry g' p' port' h' d (relabelHearts f (heading off) stack) targets' k u with
    | error e => simp [ht,bind,Except.bind,Pure.pure,Except.pure] at hz
    | ok v =>
      have hout:=entryOutside_checkedOff hf hm hstep hsz hzStack.1 hzStack.2 hget hget'
        (by simp [relabelHearts]) (htarg k (by simp)) (hsweep k (by simp))
        (fun hd=>by have h:=hax hd; simp only [axialLoopCheck,Bool.and_eq_true] at h; simpa [hd] using h.1) hc.1 v ht
      cases v with
      | done u' =>
        simp [ht,bind,Except.bind,Pure.pure,Except.pure] at hz
        subst z
        exact hout
      | yield u' =>
        simp only [ht,bind,Except.bind] at hz
        cases he : carryEntry g p port h d stack targets k r with
        | error e=>simp [he,ht,carryStepRel] at hentry
        | ok v=>
          cases v with
          | done r'=>simp [he,ht,carryStepRel] at hentry
          | yield r'=>
            have hrel : carryAccRel (fun q=>R q=true) f off r' u' := by simpa [he,ht,carryStepRel] using hentry
            have hrec : carryReadD D SweepQ R g p port h d stack targets ks r'=true := by simpa [he] using hc.2
            have hp := ih hrel (fun j hj=>hk j (by simp [hj])) (fun j hj=>htarg j (by simp [hj]))
              (fun j hj hh=>hsweep j (by simp [hj]) hh)
              (fun hd=>by have h:=hax hd; simp only [axialLoopCheck,Bool.and_eq_true] at h; simpa [he] using h.2)
              hrec z hz
            exact stable_trans hout hp
end HyperbolicBugma.ReadAudit
