import RawGaugePath
import ActualInputWinning
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullState
open HyperbolicBugma.RestrictedPathBridge HyperbolicBugma.RestrictedTransitionMain
open HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents
open HyperbolicBugma.SweepExtension
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def NoErrorUntil (g:Game.Geometry) (stop:Game.State→Prop) (s:Game.State) : Prop :=
  ∀ x k,Segments.Path (RawAction g) s x k→¬stop x→∀ d:Facing,∃ out,Game.transition g x d.val=.ok out

/-- Reflection of an arbitrary canonical typed path only up to the first
    source stop. The short-sweep extension is used only at source states
    which satisfy the supplied pre-stop safety condition. -/
theorem typed_reverse_until {n:Nat} {off:Nat→Nat} {g g' g'' : Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    (E:Extends g' g'') (Hg:StepSafe g'') (Hs:SweepSafe g'')
    {stop:Game.State→Prop} {s t:Game.State} (H:Rel n off s t) (HL:LiveHero s)
    {z u:FullState.State g''.rows.size}
    (Ht:RestrictedStateRel.Rel t z) (Hgood:goodState g''.rows.size t)
    (HS:NoErrorUntil g stop s)
    {k:Nat} (P:Segments.Path (FullAction (FullBridge.adaptGeometry g'')) z u k) :
    (∃ v l,Segments.Path (RawAction g) s v l ∧ stop v) ∨
      (∃ v,Segments.Path (RawAction g) s v k ∧ v.status=u.terminal.val) := by
  induction P generalizing s t with
  | nil=>
    exact Or.inr ⟨s,.nil _,H.2.2.2.2.symm.trans Ht.terminal⟩
  | @cons z b u k h P ih=>
    by_cases Hstop:stop s
    · exact Or.inl ⟨s,0,.nil _,Hstop⟩
    · obtain ⟨d,hd⟩:=h
      obtain ⟨ans,he⟩:=HS s 0 (.nil _) Hstop d
      have HH:=transition_global_strong G SW HR H HL d.val
      rw [he] at HH
      cases ht:Game.transition g' t d.val with
      | error err=>rw [ht] at HH;cases ans <;> contradiction
      | ok out=>
        rw [ht] at HH
        have hExt:=transition_ok E _ _ _ ht
        have hRel:=transition_exact Hg Hs Ht Hgood d hExt
        rw [hd] at hRel
        cases out with
        | none=>cases hRel
        | some a=>
          cases hRel with
          | some Hrel Hgood'=>
            cases ans with
            | none=>contradiction
            | some v=>
              have hv:RawAction g s v:=⟨d.val,d.isLt,he⟩
              have HV:LiveHero v:=live_after_raw hv
              have HS':NoErrorUntil g stop v:=fun x l Q hs d=>HS x (l+1) (.cons hv Q) hs d
              rcases ih HH HV Hrel Hgood' HS' with ⟨w,l,hw,hs⟩|⟨w,hw,hs⟩
              · exact Or.inl ⟨w,l+1,.cons hv hw,hs⟩
              · exact Or.inr ⟨w,.cons hv hw,hs⟩


theorem typed_forward_any {n:Nat} {off:Nat→Nat} {g g' g'' : Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    (E:Extends g' g'') (Hg:StepSafe g'') (Hs:SweepSafe g'')
    {s t v:Game.State} (H:Rel n off s t) (HL:LiveHero s)
    {z:FullState.State g''.rows.size}
    (Ht:RestrictedStateRel.Rel t z) (Hgood:goodState g''.rows.size t)
    {k:Nat} (P:Segments.Path (RawAction g) s v k) :
    ∃ u,Segments.Path (FullAction (FullBridge.adaptGeometry g'')) z u k ∧ v.status=u.terminal.val := by
  obtain ⟨w,Q,Hrel,_⟩:=path_forward G SW HR H HL P
  obtain ⟨u,R,Hw,_⟩:=lift_path Hg Hs (lift_raw E Q) Ht Hgood
  exact ⟨u,R,Hrel.2.2.2.2.symm.trans Hw.terminal⟩
    
end HyperbolicBugma.RawGauge
