import RawGaugeGood
import RawLivePlayer
import RestrictedPathBridge
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullState
set_option maxHeartbeats 2000000

def LiveHero (s:Game.State) : Prop := s.status=0→s.cells[s.player]!.id≠0

def NoError (g:Game.Geometry) (s:Game.State) : Prop :=
  ∀ x k,Segments.Path (RawAction g) s x k→∀ d:Facing,∃ out,Game.transition g x d.val=.ok out

theorem live_after_raw {g:Game.Geometry} {s t:Game.State} (h:RawAction g s t) : LiveHero t := by
  obtain ⟨d,hd,he⟩:=h
  intro hl
  have H:=transition_live g s t d he hl
  omega

theorem path_forward {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t u:Game.State} {k:Nat} (H:Rel n off s t) (HL:LiveHero s)
    (P:Segments.Path (RawAction g) s u k) :
    ∃ v,Segments.Path (RawAction g') t v k ∧ Rel n off u v ∧ LiveHero u := by
  induction P generalizing t with
  | nil=>exact ⟨t,.nil _,H,HL⟩
  | @cons s a u k h P ih=>
    obtain ⟨d,hd,he⟩:=h
    obtain ⟨b,hb,Hb⟩:=transition_global_success G SW HR H HL he
    have Ha:LiveHero a:=live_after_raw ⟨d,hd,he⟩
    obtain ⟨v,hv,Hv,Hu⟩:=ih Hb Ha
    exact ⟨v,.cons ⟨d,hd,hb⟩ hv,Hv,Hu⟩

theorem path_reverse {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t v:Game.State} {k:Nat} (H:Rel n off s t) (HL:LiveHero s) (HS:NoError g s)
    (P:Segments.Path (RawAction g') t v k) :
    ∃ u,Segments.Path (RawAction g) s u k ∧ Rel n off u v ∧ LiveHero u := by
  induction P generalizing s with
  | nil=>exact ⟨s,.nil _,H,HL⟩
  | @cons t b v k h P ih=>
    obtain ⟨d,hd,he⟩:=h
    obtain ⟨ans,hs⟩:=HS s 0 (.nil _) ⟨d,hd⟩
    have HH:=transition_global_strong G SW HR H HL d
    rw [hs,he] at HH
    cases ans with
    | none=>contradiction
    | some a=>
      have ha:RawAction g s a:=⟨d,hd,hs⟩
      have Ha:LiveHero a:=live_after_raw ha
      have HS':NoError g a:=by
        intro x l Q d
        exact HS x (l+1) (.cons ha Q) d
      obtain ⟨u,hu,Hu,Hlive⟩:=ih HH Ha HS'
      exact ⟨u,.cons ha hu,Hu,Hlive⟩

theorem target_no_error {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t:Game.State} (H:Rel n off s t) (HL:LiveHero s) (HS:NoError g s) :
    NoError g' t := by
  intro v k P d
  obtain ⟨u,Pu,Huv,Hlive⟩:=path_reverse G SW HR H HL HS P
  obtain ⟨ans,he⟩:=HS u k Pu d
  have HH:=transition_global_strong G SW HR Huv Hlive d.val
  rw [he] at HH
  cases hb:Game.transition g' v d.val with
  | error e=>rw [hb] at HH;cases ans <;> contradiction
  | ok out=>exact ⟨out,rfl⟩

theorem win_iff {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t:Game.State} (H:Rel n off s t) (HL:LiveHero s) (HS:NoError g s) :
    (∃ u k,Segments.Path (RawAction g) s u k ∧ u.status=1)↔
      (∃ v k,Segments.Path (RawAction g') t v k ∧ v.status=1) := by
  constructor
  · rintro ⟨u,k,P,hw⟩
    obtain ⟨v,Q,Huv,_⟩:=path_forward G SW HR H HL P
    exact ⟨v,k,Q,Huv.2.2.2.2.trans hw⟩
  · rintro ⟨v,k,P,hw⟩
    obtain ⟨u,Q,Huv,_⟩:=path_reverse G SW HR H HL HS P
    exact ⟨u,k,Q,Huv.2.2.2.2.symm.trans hw⟩

theorem source_path_good {g:Game.Geometry}
    (Hg:RestrictedScanBridge.StepSafe g) (Hs:RestrictedEvents.SweepSafe g)
    {s u:Game.State} {k:Nat} (H:RestrictedEncoding.goodState g.rows.size s)
    (P:Segments.Path (RawAction g) s u k) : RestrictedEncoding.goodState g.rows.size u := by
  obtain ⟨t,ht,_⟩:=RestrictedEncoding.stateOf_good H
  have Hrel:=RestrictedStateRel.from_stateOf H ht
  obtain ⟨_,_,_,Hgood⟩:=RestrictedPathBridge.lift_path Hg Hs P Hrel H
  exact Hgood

theorem target_path_good {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    (Hg:RestrictedScanBridge.StepSafe g) (Hs:RestrictedEvents.SweepSafe g)
    {s t v:Game.State} {k:Nat} (H:Rel n off s t) (Hgood:RestrictedEncoding.goodState n s)
    (HL:LiveHero s) (HS:NoError g s) (P:Segments.Path (RawAction g') t v k) :
    RestrictedEncoding.goodState n v := by
  obtain ⟨u,Q,Huv,_⟩:=path_reverse G SW HR H HL HS P
  have Hgs:RestrictedEncoding.goodState g.rows.size s:=by simpa [G.1] using Hgood
  have Hgu:RestrictedEncoding.goodState n u:=by simpa [G.1] using source_path_good Hg Hs Hgs Q
  exact good_gauge Hgu Huv.2.1 Huv.2.2

/-- A canonical-frame change preserves winning reachability and the noerror
    invariant of the source atlas, with the same path lengths. -/
theorem gauge_win_noerror {n:Nat} {off:Nat→Nat} {g g':Game.Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t:Game.State} (hs:RestrictedEncoding.goodState n s) (ht:RestrictedEncoding.goodState n t)
    (H:DamageFrame.related (fun p=>p<n) id off s t)
    (HL:LiveHero s) (HS:NoError g s) :
    NoError g' t ∧
    ((∃ u k,Segments.Path (RawAction g) s u k ∧ u.status=1)↔
      (∃ v k,Segments.Path (RawAction g') t v k ∧ v.status=1)) := by
  have hr:=rel_init hs ht H
  exact ⟨target_no_error G SW HR hr HL HS,win_iff G SW HR hr HL HS⟩
end HyperbolicBugma.RawGauge
