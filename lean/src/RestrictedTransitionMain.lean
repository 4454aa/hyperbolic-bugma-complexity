import RestrictedContinue
namespace HyperbolicBugma.RestrictedTransitionMain
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep
open HyperbolicBugma.RestrictedEvents HyperbolicBugma.RestrictedFollow HyperbolicBugma.RestrictedFinish
open HyperbolicBugma.RestrictedTransition

open HyperbolicBugma.RestrictedContinue

theorem commitPush_player (s:Game.State) (xs:List (Nat×Nat×Nat)) :
    (Game.commitPush s xs).player=s.player := by
  unfold Game.commitPush
  generalize h:xs.reverse=ys
  clear h
  induction ys generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨q,r,h⟩
    simp only [List.foldl_cons]
    rw [ih]
    rfl

theorem transition_exact {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size}
    (H:Rel s t) (Hgood:goodState g.rows.size s) (d:Facing)
    {X:Option Game.State} (HX:Game.transition g s d.val=.ok X) :
    MoveRel X (FullRules.transition (adaptGeometry g) t d) := by
  rw [TransitionFrame.transition_eq] at HX
  rw [typedSplit_eq _ (fun _=>rfl)]
  unfold TransitionFrame.transitionSplit at HX
  unfold typedSplit
  simp only [show ¬4≤d.val from Nat.not_le_of_lt d.isLt,decide_false,Bool.or_false] at HX
  by_cases ht:s.status=0
  · have ht':t.terminal=0:=Fin.ext (H.terminal.symm.trans ht)
    simp only [ht,ht',bne_self_eq_false,if_false] at HX ⊢
    let p:=t.player
    let h:=heading t p
    let port:=face (h.val+d.val)
    let stack:=FullRules.scan (adaptGeometry g) t p
    have Hh:h.val=s.cells[p.val]!.h:=heading_eq H p
    have Hp:s.player=p.val:=H.player
    have Hstack:∀ x∈stack,Game.heart x.2.2=true:=by
      intro x hx
      have hh:=scan_heart hx
      exact (heart_eq x.2.2).symm.trans hh
    have Hscan:stack.map forgetHeart=Game.scan g s p.val:=scan_exact Hg H Hgood p
    have Hstep:=step_exact Hg p port
    rw [Hp,←Hh] at HX
    change (FullRules.scan (adaptGeometry g) t p).map forgetHeart=Game.scan g s p.val at Hscan
    rw [←Hscan] at HX
    change ( (adaptGeometry g).step p port).map forgetPose = Game.step g p.val ((h.val+d.val)%4) at Hstep
    rw [←Hstep] at HX
    cases hS:(adaptGeometry g).step p port with
    | none=>
      simp only [hS,Option.map_none] at HX
      simp only [Bool.false_eq_true,if_false,Option.map_none,bind,Except.bind,Pure.pure,Except.pure] at HX
      simp only [Bool.false_eq_true,if_false,bind,Option.bind]
      cases HX
      exact MoveRel.none
    | some z=>
      rcases z with ⟨q,td⟩
      simp only [hS,Option.map_some,forgetPose] at HX
      rw [show Option.map forgetPose (some (q,td))=some (q.val,td.val) from rfl] at HX
      simp only [Bool.false_eq_true,if_false,bind,Except.bind,Pure.pure,Except.pure] at HX
      simp only [Bool.false_eq_true,if_false,bind,Option.bind]
      rw [RestrictedStateRel.id_eq H,heart_eq]
      by_cases Hheart:Game.heart s.cells[q.val]!.id=true
      · simp only [Hheart,if_true] at HX ⊢
        have HP:=pushPlan_exact Hg H none q td
        change (FullRules.pushPlan (adaptGeometry g) t q td).map (List.map forgetPush)=Game.pushPlan g s q.val td.val at HP
        rw [←HP] at HX
        cases Hpush:FullRules.pushPlan (adaptGeometry g) t q td with
        | none=>
          simp only [Hpush,Option.map_none,bind,Except.bind,Pure.pure,Except.pure] at HX
          try simp only [Hpush,Option.map_none,bind,Option.bind]
          cases HX
          exact MoveRel.none
        | some ps=>
          simp only [Hpush,Option.map_some,bind,Except.bind,Pure.pure,Except.pure] at HX
          try simp only [Hpush,Option.map_some,bind,Option.bind]
          have HC:=commitPush_exact H Hgood ps
          have Hp':(Game.commitPush s (ps.map forgetPush)).player=p.val:=(commitPush_player s _).trans Hp
          exact continue_exact Hg Hs HC.1 HC.2 p q port h d td Hp' stack Hstack HX
      · have Hfalse:Game.heart s.cells[q.val]!.id=false:=Bool.eq_false_iff.mpr Hheart
        try simp only [Hfalse,Bool.false_eq_true,if_false,bind,Except.bind,Pure.pure,Except.pure] at HX
        try simp only [Hfalse,Bool.false_eq_true,if_false,bind,Option.bind]
        simpa only [fullContinue,RestrictedStateRel.id_eq H,bind,Option.bind] using
          continue_exact Hg Hs H Hgood p q port h d td Hp stack Hstack HX
  · have ht':t.terminal≠0:=fun hh=>ht (H.terminal.trans (congrArg Fin.val hh))
    simp [ht] at HX
    simp [ht']
    cases HX
    exact MoveRel.none

end HyperbolicBugma.RestrictedTransitionMain
