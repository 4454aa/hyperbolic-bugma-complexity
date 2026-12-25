import RestrictedGroup
import SweepScratchBound
import SweepActual
namespace HyperbolicBugma.RestrictedSweep
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup

def forgetGroups {n:Nat} (gs:List (List (FullRules.Event n))) : List (List Game.Event) :=
  gs.map (List.map forgetEvent)

def groupEntry {n:Nat} (gs:List (List (FullRules.Event n))) (ev:FullRules.Event n) :=
  match gs with
  | []=>[[ev]]
  | []::rest=>[ev]::rest
  | (a::as)::rest=>if a.rank==ev.rank then (ev::a::as)::rest else [ev]::gs

theorem groupEntry_exact {n:Nat} (gs:List (List (FullRules.Event n))) (ev:FullRules.Event n) :
    SweepFrame.pushGroupEntry (forgetGroups gs) (forgetEvent ev)=forgetGroups (groupEntry gs ev) := by
  cases gs with
  | nil=>rfl
  | cons a gs=>
    cases a with
    | nil=>rfl
    | cons e es=>
      simp [forgetGroups,groupEntry,forgetEvent,SweepFrame.pushGroupEntry]
      split <;> rfl

theorem foldGroups_exact {n:Nat} (es:List (FullRules.Event n)) (gs:List (List (FullRules.Event n))) :
    (es.map forgetEvent).foldl SweepFrame.pushGroupEntry (forgetGroups gs)=
      forgetGroups (es.foldl groupEntry gs) := by
  induction es generalizing gs with
  | nil=>rfl
  | cons ev es ih=>
    simp only [List.map_cons,List.foldl_cons,groupEntry_exact]
    exact ih _

theorem groups_exact {n:Nat} (es:List (FullRules.Event n)) :
    Game.eventGroups (es.map forgetEvent)=forgetGroups (FullRules.eventGroups es) := by
  change ((es.map forgetEvent).foldl SweepFrame.pushGroupEntry []).reverse.map List.reverse=
    forgetGroups ((es.foldl groupEntry []).reverse.map List.reverse)
  rw [show ([]:List (List Game.Event))=forgetGroups ([]:List (List (FullRules.Event n))) from rfl,
    foldGroups_exact]
  simp [forgetGroups,List.map_reverse,List.map_map,Function.comp_def]

theorem filter_exact {n:Nat} (es:List (FullRules.Event n)) (rank:Nat) :
    (es.map forgetEvent).filter (fun ev=>ev.rankEnd≥rank)=
      (es.filter (fun ev=>ev.rankEnd≥rank)).map forgetEvent := by
  induction es with
  | nil=>rfl
  | cons ev es ih=>
    by_cases h:ev.rankEnd≥rank <;> simp [h,forgetEvent,ih]

theorem occupied_exact {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t)
    (p:Fin n) (ev:FullRules.Event n) :
    SweepFrame.occupied s p.val (forgetEvent ev)=SweepScratchBound.occupied t p ev := by
  cases hc:ev.cell with
  | none=>simp [SweepFrame.occupied,SweepScratchBound.occupied,forgetEvent,hc]
  | some q=>
    have Hneq : (q.val != p.val)=(q != p) := by
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    simp [SweepFrame.occupied,SweepScratchBound.occupied,forgetEvent,hc,Hneq,RestrictedStateRel.id_eq H]

theorem any_occupied_exact {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t)
    (p:Fin n) (es:List (FullRules.Event n)) :
    (es.map forgetEvent).any (SweepFrame.occupied s p.val)=es.any (SweepScratchBound.occupied t p) := by
  induction es with
  | nil=>rfl
  | cons ev es ih=>simp only [List.map_cons,List.any_cons,occupied_exact H,ih]

structure AccRel {n:Nat} (a:SweepFrame.SweepAcc) (b:SweepScratchBound.SweepAcc n) : Prop where
  tag : a.1=b.1.map (fun _=>none)
  active : a.2.1=b.2.1.map forgetEvent
  moved : a.2.2.1=b.2.2.1.map Fin.val
  state : Rel a.2.2.2 b.2.2.2
  good : goodState n a.2.2.2

inductive StepRel {n:Nat} : ForInStep SweepFrame.SweepAcc→ForInStep (SweepScratchBound.SweepAcc n)→Prop where
  | done {a b} : AccRel a b→StepRel (.done a) (.done b)
  | yield {a b} : AccRel a b→StepRel (.yield a) (.yield b)

theorem entry_exact {g:Game.Geometry} (Hg:StepSafe g) (p:Fin g.rows.size)
    (group:List (FullRules.Event g.rows.size)) {a:SweepFrame.SweepAcc} {b:SweepScratchBound.SweepAcc g.rows.size}
    (H:AccRel a b) :
    StepRel (SweepFrame.sweepEntry g p.val (group.map forgetEvent) a)
      (SweepScratchBound.entry (adaptGeometry g) p group b) := by
  have Hr:=groupPush_exact Hg H.state H.good group p
  cases group with
  | nil=>
    simp [SweepFrame.sweepEntry,SweepScratchBound.entry,Id.run,bind,Pure.pure]
    exact StepRel.yield ⟨rfl,H.active,H.moved,H.state,H.good⟩
  | cons ev es=>
    simp only [SweepFrame.sweepEntry,SweepScratchBound.entry,Id.run,bind,Pure.pure,List.map_cons,List.head?_cons]
    generalize hA:Game.groupPush g a.snd.snd.snd ((ev::es).map forgetEvent) p.val=X at Hr ⊢
    cases ht:FullRules.groupPush (adaptGeometry g) b.snd.snd.snd (ev::es) p with
    | none=>
      rw [ht] at Hr
      cases Hr with
      | none=>
        simp only [ht]
        simp only [List.map_cons] at hA
        rw [hA]
        exact StepRel.done ⟨rfl,H.active,H.moved,H.state,H.good⟩
    | some z=>
      rcases z with ⟨t,ns⟩
      rw [ht] at Hr
      cases Hr with
      | some Hstate Hgood Hms=>
        simp only [ht]
        simp only [List.map_cons] at hA
        rw [hA]
        simp only [H.active,H.moved,Hms]
        change StepRel (if (((b.snd.fst.map forgetEvent).filter (fun v=>v.rankEnd≥ev.rank))++((ev::es).map forgetEvent)).any (SweepFrame.occupied _ p.val) then _ else _) _
        simp only [filter_exact,←List.map_append]
        rw [any_occupied_exact Hstate]
        split
        · exact StepRel.done ⟨rfl,by simp [List.map_append,forgetEvent],rfl,Hstate,Hgood⟩
        · exact StepRel.yield ⟨rfl,by simp [List.map_append,forgetEvent],rfl,Hstate,Hgood⟩

theorem loop_exact {g:Game.Geometry} (Hg:StepSafe g) (p:Fin g.rows.size)
    (groups:List (List (FullRules.Event g.rows.size)))
    {a:SweepFrame.SweepAcc} {b:SweepScratchBound.SweepAcc g.rows.size} (H:AccRel a b) :
    AccRel (SweepFrame.sweepLoop g p.val (forgetGroups groups) a)
      (SweepScratchBound.loop (adaptGeometry g) p groups b) := by
  induction groups generalizing a b with
  | nil=>exact H
  | cons group groups ih=>
    have Hr:=entry_exact Hg p group H
    simp only [forgetGroups,List.map_cons,SweepFrame.sweepLoop,SweepScratchBound.loop]
    generalize hA:SweepFrame.sweepEntry g p.val (group.map forgetEvent) a=A at Hr ⊢
    generalize hB:SweepScratchBound.entry (adaptGeometry g) p group b=B at Hr ⊢
    cases Hr with
    | done h=>exact h
    | yield h=>exact ih h

def validTag {n:Nat} (a:SweepScratchBound.SweepAcc n) : Prop := a.1=none∨a.1=some none

theorem entry_tag {n:Nat} (g:FullRules.Geometry n) (a:Fin n)
    (group:List (FullRules.Event n)) (r:SweepScratchBound.SweepAcc n) :
    validTag (match SweepScratchBound.entry g a group r with | .done v=>v | .yield v=>v) := by
  unfold SweepScratchBound.entry
  simp only [Id.run,bind,Pure.pure]
  cases he:group.head? with
  | none=>exact Or.inl rfl
  | some ev=>
    cases ht:FullRules.groupPush g r.snd.snd.snd group a with
    | none=>exact Or.inr rfl
    | some z=>
      rcases z with ⟨t,ns⟩
      simp only [he,ht]
      by_cases hn:((r.snd.fst.filter (fun e=>e.rankEnd≥ev.rank)++group).any (SweepScratchBound.occupied t a))=true
      · simp [hn,validTag]
      · simp [hn,validTag]

theorem loop_tag {n:Nat} (g:FullRules.Geometry n) (p:Fin n)
    (groups:List (List (FullRules.Event n))) (b:SweepScratchBound.SweepAcc n) (Hb:validTag b) :
    validTag (SweepScratchBound.loop g p groups b) := by
  induction groups generalizing b with
  | nil=>exact Hb
  | cons ev groups ih=>
    have h:=entry_tag g p ev b
    unfold SweepScratchBound.loop
    cases he:SweepScratchBound.entry g p ev b with
    | done r=>simpa [he] using h
    | yield r=>exact ih r (by simpa [he] using h)

theorem sweep_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t) (Hgood:goodState g.rows.size s)
    (p q:Fin g.rows.size) (es:List (FullRules.Event g.rows.size)) :
    ResultRel (Game.sweepApply g s p.val q.val (es.map forgetEvent))
      (FullRules.sweepApply (adaptGeometry g) t p q es) := by
  rw [SweepFrame.sweepApply_planned,SweepScratchBound.sweepApply_eq_planned]
  unfold SweepFrame.sweepPlanned SweepScratchBound.sweepPlanned
  rw [groups_exact]
  let gs:=FullRules.eventGroups es
  let A: SweepFrame.SweepAcc := ⟨none,[],[],s⟩
  let B: SweepScratchBound.SweepAcc g.rows.size := ⟨none,[],[],t⟩
  have Hinit:AccRel A B:=⟨rfl,rfl,rfl,H,Hgood⟩
  have Hloop:=loop_exact Hg p gs Hinit
  have Htag:=loop_tag (adaptGeometry g) p gs B (Or.inl rfl)
  generalize hA:SweepFrame.sweepLoop g p.val (forgetGroups gs) A=u at Hloop ⊢
  generalize hB:SweepScratchBound.loop (adaptGeometry g) p gs B=v at Hloop Htag ⊢
  dsimp only
  rcases Htag with hv|hv
  · have hu:u.1=none:=by rw [Hloop.tag,hv];rfl
    simp only [hu,hv]
    rw [RestrictedStateRel.id_eq Hloop.state]
    split
    · exact ResultRel.none
    · exact ResultRel.some Hloop.state Hloop.good Hloop.moved
  · have hu:u.1=some none:=by rw [Hloop.tag,hv];rfl
    simp only [hu,hv]
    exact ResultRel.none

end HyperbolicBugma.RestrictedSweep
