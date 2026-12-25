import RawGaugePush
import SweepActual
import EmptySweepExact
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame
set_option maxHeartbeats 2000000

def SweepRel (n:Nat) (off:Nat→Nat) (r u:SweepAcc) : Prop :=
  (r.1=none ∨ r.1=some none) ∧ u.1=r.1 ∧
    u.snd.fst=r.snd.fst.map (mapEvent id off) ∧ u.snd.snd.fst=r.snd.snd.fst ∧
    Rel n off r.snd.snd.snd u.snd.snd.snd ∧ eventsIn (fun q=>q<n) r.snd.fst

def SweepStepRel (n:Nat) (off:Nat→Nat) : ForInStep SweepAcc→ForInStep SweepAcc→Prop
  | .done r,.done u=>SweepRel n off r u
  | .yield r,.yield u=>SweepRel n off r u
  | _,_=>False

theorem sweepEntry_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g') {a:Nat}
    {r u:SweepAcc} {group:List Event} (hm:SweepRel n off r u)
    (he:∀ e∈group,EventValid n e) :
    SweepStepRel n off (sweepEntry g a group r)
      (sweepEntry g' a (group.map (mapEvent id off)) u) := by
  have hgroup:=group_global hm.2.2.2.2.1 G (p:=a) he
  have her:eventsIn (fun q=>q<n) group:=fun ev hm q=> (he ev hm).1 q
  rcases hm with ⟨_,htag,hactive,hmoved,hrel,hreg⟩
  cases group with
  | nil=>simp [sweepEntry,Id.run,SweepStepRel,SweepRel,hactive,hmoved,hrel,hreg]
  | cons ev es=>
    have hp:eventsIn (fun q=>q<n) (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es):=
      eventsIn_append (eventsIn_filter hreg) her
    cases hg:groupPush g r.snd.snd.snd (ev::es) a with
    | none=>
      cases hg':groupPush g' u.snd.snd.snd (mapEvent id off ev :: es.map (mapEvent id off)) a with
      | none=>simp [sweepEntry,Id.run,SweepStepRel,SweepRel,hg,hg',hactive,hmoved,hrel,hreg]
      | some v=>simp [GroupRel,hg,hg'] at hgroup
    | some v=>
      cases hg':groupPush g' u.snd.snd.snd (mapEvent id off ev :: es.map (mapEvent id off)) a with
      | none=>simp [GroupRel,hg,hg'] at hgroup
      | some v'=>
        rcases v with ⟨s,ms⟩
        rcases v' with ⟨t,ns⟩
        simp only [List.map_cons,hg,hg'] at hgroup
        obtain ⟨hnew,hmov⟩:=hgroup
        have hact : (u.snd.fst.filter (fun e=>e.rankEnd≥(mapEvent id off ev).rank) ++ (ev::es).map (mapEvent id off)) =
            (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es).map (mapEvent id off) := by
          rw [hactive]
          change ((r.snd.fst.map (mapEvent id off)).filter (fun e=>e.rankEnd≥ev.rank) ++ (ev::es).map (mapEvent id off)) = _
          rw [filter_active,List.map_append]
        have hAny:=any_occupied_commutes hnew.2.2.1 (f:=id) (fun _ _ h=>h) (a:=a) hp
        simp only [id_eq] at hAny
        simp only [sweepEntry,Id.run,List.head?_cons,List.map_cons,hg,hg',bind,Pure.pure]
        have hact' : (u.snd.fst.filter (fun e=>e.rankEnd≥(mapEvent id off ev).rank) ++ mapEvent id off ev :: es.map (mapEvent id off)) =
            (r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank) ++ ev::es).map (mapEvent id off) := hact
        rw [hact',hAny]
        have hmm:u.snd.snd.fst++ns=r.snd.snd.fst++ms:=by rw [hmoved,hmov]
        split
        · exact ⟨Or.inr rfl,rfl,rfl,hmm,hnew,hp⟩
        · exact ⟨Or.inl rfl,rfl,rfl,hmm,hnew,hp⟩

theorem sweepLoop_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {a:Nat} {gs:List (List Event)}
    (he:∀ group∈gs,∀ e∈group,EventValid n e)
    {r u:SweepAcc} (hm:SweepRel n off r u) :
    SweepRel n off (sweepLoop g a gs r) (sweepLoop g' a (relabelGroup id off gs) u) := by
  induction gs generalizing r u with
  | nil=>exact hm
  | cons group gs ih=>
    have hstep:=sweepEntry_global G (a:=a) hm (he group (by simp))
    simp only [relabelGroup,List.map_cons,sweepLoop]
    cases hs:sweepEntry g a group r with
    | done r'=>
      cases hu:sweepEntry g' a (group.map (mapEvent id off)) u with
      | done u'=>exact (by simpa [hs,hu,SweepStepRel] using hstep)
      | yield u'=>simp [hs,hu,SweepStepRel] at hstep
    | yield r'=>
      cases hu:sweepEntry g' a (group.map (mapEvent id off)) u with
      | done u'=>simp [hs,hu,SweepStepRel] at hstep
      | yield u'=>
        exact ih (fun gr h=>he gr (by simp [h])) (by simpa [hs,hu,SweepStepRel] using hstep)

theorem sweep_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {a b:Nat} {s t:State} {es:List Event} (H:Rel n off s t) (hb:b<n)
    (he:∀ e∈es,EventValid n e) :
    GroupRel n off (sweepApply g s a b es) (sweepApply g' t a b (es.map (mapEvent id off))) := by
  rw [sweepApply_planned,sweepApply_planned]
  unfold sweepPlanned
  rw [eventGroups_commutes]
  let r:SweepAcc:=⟨none,[],[],s⟩
  let u:SweepAcc:=⟨none,[],[],t⟩
  have hm:SweepRel n off r u:=⟨Or.inl rfl,rfl,rfl,rfl,H,by simp [r,eventsIn]⟩
  have he' : ∀ group∈eventGroups es,∀ e∈group,EventValid n e:=by
    intro gr hgr ev hev
    exact he ev (HyperbolicBugma.EmptySweepExact.group_members hgr hev)
  have hloop:=sweepLoop_global G (a:=a) he' hm
  generalize hr:sweepLoop g a (eventGroups es) r=r' at hloop
  generalize hu:sweepLoop g' a (relabelGroup id off (eventGroups es)) u=u' at hloop
  dsimp only
  rcases hloop with ⟨htag,htag',_,hmov,hrel,_⟩
  rcases htag with h|h
  · have hid:u'.snd.snd.snd.cells[b]!.id=r'.snd.snd.snd.cells[b]!.id:=related_id hrel.2.2 hb
    simp only [htag',h,hid]
    split
    · trivial
    · exact ⟨hrel,hmov⟩
  · simp [htag',h,GroupRel]
end HyperbolicBugma.RawGauge
