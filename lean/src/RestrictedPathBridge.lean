import RestrictedActualFrame
import RealFirstCompose

namespace HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.FullBridge
open HyperbolicBugma.RestrictedTransition HyperbolicBugma.RestrictedTransitionMain
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma

/-- Exact typed engine relation used in the final reachability problem. -/
def FullAction {n:Nat} (g:FullRules.Geometry n) (s t:FullState.State n) : Prop :=
  ∃ d:Facing,FullRules.transition g s d=some t

/-- The original unbounded path relation lifts directly, preserving all
state data, not just first-return endpoints. -/
theorem lift_path {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {s u:Game.State} {n:Nat} (P:Segments.Path (RawAction g) s u n)
    {t:FullState.State g.rows.size} (H:Rel s t) (Hgood:goodState g.rows.size s) :
    ∃ v,Segments.Path (FullAction (adaptGeometry g)) t v n∧Rel u v∧goodState g.rows.size u := by
  induction P generalizing t with
  | nil =>exact ⟨t,.nil _,H,Hgood⟩
  | @cons s a u n h P ih =>
    obtain ⟨d,hd,he⟩:=h
    let fd:Facing:=⟨d,hd⟩
    have Hmove:=transition_exact Hg Hs H Hgood fd he
    generalize ht:FullRules.transition (adaptGeometry g) t fd = T at Hmove
    cases T with
    | none=>cases Hmove
    | some b=>
      cases Hmove with
      | some Hrel Hgood' =>
        obtain ⟨v,hp,hrel,hg⟩:=ih Hrel Hgood'
        exact ⟨v,.cons ⟨fd,ht⟩ hp,hrel,hg⟩

/-- Reflection needs only the no-error invariant on the legacy reachable
subsystem. It is enough to certify it on reachable prefixes, not on every
unrelated board allowed by the parser. -/
theorem reflect_path {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} {u:FullState.State g.rows.size}
    {n:Nat} (P:Segments.Path (FullAction (adaptGeometry g)) t u n)
    (H:Rel s t) (Hgood:goodState g.rows.size s)
    (Hsafe:∀ x k,Segments.Path (RawAction g) s x k→∀ d:Facing,∃ ans,Game.transition g x d.val=.ok ans) :
    ∃ v,Segments.Path (RawAction g) s v n∧Rel v u∧goodState g.rows.size v := by
  induction P generalizing s with
  | nil=>exact ⟨s,.nil _,H,Hgood⟩
  | @cons t a u n h P ih =>
    obtain ⟨d,ht⟩:=h
    obtain ⟨ans,he⟩:=Hsafe s 0 (.nil _) d
    have Hmove:=transition_exact Hg Hs H Hgood d he
    rw [ht] at Hmove
    cases ans with
    | none=>cases Hmove
    | some b=>
      cases Hmove with
      | some Hrel Hgood' =>
        have hact:RawAction g s b:=⟨d.val,d.isLt,he⟩
        have Hsafe':∀ x k,Segments.Path (RawAction g) b x k→∀ d:Facing,∃ ans,Game.transition g x d.val=.ok ans:=by
          intro x k hx d
          exact Hsafe x (k+1) (.cons hact hx) d
        obtain ⟨v,hp,hrel,hg⟩:=ih Hrel Hgood' Hsafe'
        exact ⟨v,.cons hact hp,hrel,hg⟩

theorem win_iff {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t) (Hgood:goodState g.rows.size s)
    (Hsafe:∀ x k,Segments.Path (RawAction g) s x k→∀ d:Facing,∃ ans,Game.transition g x d.val=.ok ans) :
    (∃ u n,Segments.Path (RawAction g) s u n∧u.status=1)↔
      (∃ v n,Segments.Path (FullAction (adaptGeometry g)) t v n∧v.terminal=1) := by
  constructor
  · rintro ⟨u,n,P,hu⟩
    obtain ⟨v,hp,hr,_⟩:=lift_path Hg Hs P H Hgood
    exact ⟨v,n,hp,Fin.ext (hr.terminal.symm.trans hu)⟩
  · rintro ⟨v,n,P,hv⟩
    obtain ⟨u,hp,hr,_⟩:=reflect_path Hg Hs P H Hgood Hsafe
    exact ⟨u,n,hp,hr.terminal.trans (congrArg Fin.val hv)⟩

end HyperbolicBugma.RestrictedPathBridge
