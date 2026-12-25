import RestrictedFinish
import GroupActualBound
import GroupActual
namespace HyperbolicBugma.RestrictedGroup
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush
open HyperbolicBugma.GroupActualBound

def forgetEvent {n:Nat} (ev:FullRules.Event n) : Game.Event :=
  ⟨ev.cell.map Fin.val,ev.port.map Fin.val,ev.rank,ev.rankEnd⟩

def forgetAcc {n:Nat} (a:RawAcc n) : SweepFrame.Acc :=
  ⟨a.1.map (fun _=>none),a.2.1.map Fin.val,a.2.2.1.map forgetPush,a.2.2.2.map Fin.val⟩

def forgetStep {n:Nat} : ForInStep (RawAcc n)→ForInStep SweepFrame.Acc
  | .done a=>.done (forgetAcc a)
  | .yield a=>.yield (forgetAcc a)

theorem forget_cells {n:Nat} (ps:List (FullRules.Push n)) :
    (ps.map forgetPush).flatMap (fun (q,r,_)=>[q,r]) =
      (ps.flatMap (fun (q,r,_)=>[q,r])).map Fin.val := by
  induction ps with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨q,r,h⟩
    simp [forgetPush,ih]

theorem forget_sources {n:Nat} (ps:List (FullRules.Push n)) :
    (ps.map forgetPush).map Prod.fst=(ps.map Prod.fst).map Fin.val := by
  simp [List.map_map,Function.comp_def,forgetPush]

theorem forget_contains {n:Nat} (xs:List (Fin n)) (q:Fin n) :
    (xs.map Fin.val).contains q.val=xs.contains q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · intro ⟨a,ha,he⟩
    have h:a=q:=Fin.ext he
    exact h ▸ ha
  · intro h
    exact ⟨q,h,rfl⟩

theorem forget_conflicts {n:Nat} (cells touched:List (Fin n)) :
    (cells.map Fin.val).any (fun q=>(touched.map Fin.val).contains q)=
      cells.any (fun q=>touched.contains q) := by
  induction cells with
  | nil=>rfl
  | cons q qs ih=>simp only [List.map_cons,List.any_cons,forget_contains,ih]

theorem rawEntry_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (p:Fin g.rows.size) (ev:FullRules.Event g.rows.size) (a:RawAcc g.rows.size) :
    SweepFrame.planEntry g s p.val (forgetEvent ev) (forgetAcc a)=
      forgetStep (rawEntry (adaptGeometry g) t p ev a) := by
  cases hc:ev.cell with
  | none=>simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,Id.run,bind,Pure.pure]
  | some q=>
    by_cases hq:q=p
    · subst q
      simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,Id.run,bind,Pure.pure]
    · have hq':q.val≠p.val:=fun he=>hq (Fin.ext he)
      by_cases hi:s.cells[q.val]!.id=0
      · simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,hq,hq',hi,RestrictedStateRel.id_eq H,Id.run,bind,Pure.pure]
      · by_cases hh:Game.heart s.cells[q.val]!.id=true
        · cases hp:ev.port with
          | none=>simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,hp,hq,hq',hi,hh,heart_eq,RestrictedStateRel.id_eq H,Id.run,bind,Pure.pure]
          | some port=>
            have Hpush:=pushPlan_exact Hg H (some p) q port
            cases he:FullRules.pushPlan (adaptGeometry g) t q port (some p) with
            | none=>
              simp [he] at Hpush
              simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,hp,hq,hq',hi,hh,heart_eq,RestrictedStateRel.id_eq H,Id.run,bind,Pure.pure,he,←Hpush]
            | some ps=>
              simp only [he,Option.map_some] at Hpush
              change some (ps.map forgetPush)=Game.pushPlan g s q.val port.val (some p.val) at Hpush
              simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,hp,hq,hq',hi,hh,heart_eq,RestrictedStateRel.id_eq H,Id.run,bind,Pure.pure,he,←Hpush]
              rw [forget_cells,forget_conflicts]
              split
              · rfl
              · simp [forgetPush,forget_sources,forget_cells,List.map_append,List.map_reverse]
        · simp [SweepFrame.planEntry,rawEntry,forgetEvent,forgetAcc,forgetStep,hc,hq,hq',hi,hh,heart_eq,RestrictedStateRel.id_eq H,Id.run,bind,Pure.pure]

theorem rawLoop_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (p:Fin g.rows.size) (es:List (FullRules.Event g.rows.size)) (a:RawAcc g.rows.size) :
    SweepFrame.planLoop g s p.val (es.map forgetEvent) (forgetAcc a)=
      forgetAcc (rawLoop (adaptGeometry g) t p es a) := by
  induction es generalizing a with
  | nil=>rfl
  | cons ev es ih=>
    simp only [List.map_cons,SweepFrame.planLoop,rawLoop,rawEntry_exact Hg H]
    cases h:rawEntry (adaptGeometry g) t p ev a with
    | done b=>rfl
    | yield b=>exact ih b

end HyperbolicBugma.RestrictedGroup

namespace HyperbolicBugma.RestrictedGroup
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.GroupActualBound

inductive ResultRel {n:Nat} : Option (Game.State×List Nat)→Option (FullState.State n×List (Fin n))→Prop where
  | none : ResultRel none none
  | some {s t ms ns} : Rel s t→goodState n s→ms=ns.map Fin.val→ResultRel (some (s,ms)) (some (t,ns))

theorem typed_commit_eq {n:Nat} (s:FullState.State n) (ps:List (FullRules.Push n)) :
    (forIn (m:=Id) ps s (fun (q,r,h) t=> .yield (clear (writeId t r (idAt t q) h) q)))=
      FullRules.commitPush s ps.reverse := by
  unfold FullRules.commitPush
  rw [List.reverse_reverse]
  induction ps generalizing s with
  | nil=>rfl
  | cons v vs ih=>
    rcases v with ⟨q,r,h⟩
    rw [List.forIn_cons,List.foldl_cons]
    exact ih _

theorem groupPush_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t) (Hgood:goodState g.rows.size s)
    (es:List (FullRules.Event g.rows.size)) (p:Fin g.rows.size) :
    ResultRel (Game.groupPush g s (es.map forgetEvent) p.val)
      (FullRules.groupPush (adaptGeometry g) t es p) := by
  rw [SweepFrame.groupPush_planned,groupPush_eq_planned]
  unfold SweepFrame.groupPlanned GroupBound.plannedGroup
  have hloop:=rawLoop_exact Hg H p es (⟨none,[],[],[]⟩:RawAcc g.rows.size)
  change SweepFrame.planLoop g s p.val (es.map forgetEvent) ⟨none,[],[],[]⟩=_ at hloop
  rw [hloop]
  have hsummary:=loop_summary (adaptGeometry g) t p es (⟨none,[],[],[]⟩:RawAcc g.rows.size) rfl
  change summary (rawLoop (adaptGeometry g) t p es ⟨none,[],[],[]⟩)=
    GroupBound.planLoop (adaptGeometry g) t p es ⟨false,[],[],[]⟩ at hsummary
  rw [←hsummary]
  have Htag:=rawLoop_no_success (adaptGeometry g) t p es (⟨none,[],[],[]⟩:RawAcc g.rows.size) (Or.inl rfl)
  generalize he:rawLoop (adaptGeometry g) t p es ⟨none,[],[],[]⟩=a at *
  rcases Htag with ht|ht
  · simp only [forgetAcc,summary,ht,Option.map_none,Option.isSome_none,Bool.false_eq_true,if_false,Id.run,bind,Pure.pure]
    have Hp:=commitPush_exact H Hgood a.2.2.1.reverse
    unfold Game.commitPush at Hp
    simp only [List.map_reverse,List.reverse_reverse] at Hp
    rw [typed_commit_eq]
    exact ResultRel.some Hp.1 Hp.2 rfl
  · simp only [forgetAcc,summary,ht,Option.map_some,Option.isSome_some,if_true,Id.run,bind,Pure.pure]
    exact ResultRel.none

end HyperbolicBugma.RestrictedGroup
