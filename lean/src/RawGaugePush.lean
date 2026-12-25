import RawGaugeFinish
import GaugePush
import GroupActual
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame
set_option maxHeartbeats 2000000

theorem global_agreeGauge {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') (p:Option Nat) (fuel:Nat) {q d:Nat} (hq:q<n) (hd:d<4) :
    agreeGauge g g' s t id off p fuel q d := by
  induction fuel generalizing q d with
  | zero=>trivial
  | succ f ih=>
    unfold agreeGauge
    refine ⟨related_id H.2.2 hq,related_heading_nonempty H.2.2 hq,
      (of_decide_eq_true (H.1.2.2 q hq)).1,hd,by cases p <;> rfl,?_⟩
    split
    · trivial
    · have hs:=G.2.2.2 q hq d hd
      cases he:step g q d with
      | none=>simpa [he] using hs
      | some z=>
        rcases z with ⟨r,h'⟩
        have hb:=G.2.2.1 q hq d hd r h' he
        exact ⟨hb.2,by simpa [he] using hs,ih hb.1 hb.2⟩

theorem push_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') (p:Option Nat) {q d:Nat} (hq:q<n) (hd:d<4) :
    pushPlan g' t q (heading off q d) p=(pushPlan g s q d p).map (relabel id off) := by
  have Ha:=global_agreeGauge H G p (n+1) hq hd
  unfold pushPlan
  rw [G.1,G.2.1]
  simpa only [id_eq,Option.map_id] using push_relabelGauge Ha

def MovesValid (n:Nat) (ms:List (Nat×Nat×Nat)) : Prop :=
  ∀ z∈ms,z.1<n ∧ z.2.1<n ∧ z.2.2<4

theorem pushAux_valid {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {s:State} (p:Option Nat) (fuel:Nat) {q d:Nat} (hq:q<n) (hd:d<4)
    {ms:List (Nat×Nat×Nat)} (h:pushPlanAux g s p fuel q d=some ms) : MovesValid n ms := by
  induction fuel generalizing q d ms with
  | zero=>simp [pushPlanAux] at h
  | succ f ih=>
    unfold pushPlanAux at h
    dsimp only at h
    split at h
    · have he:ms=[]:=by simpa using h.symm
      subst ms
      simp [MovesValid]
    · split at h
      · cases he:step g q d with
        | none=>simp [he,bind,Option.bind] at h
        | some z=>
          rcases z with ⟨r,h'⟩
          have hb:=G.2.2.1 q hq d hd r h' he
          simp only [he,bind,Option.bind] at h
          cases ht:pushPlanAux g s p f r h' with
          | none=>simp [ht] at h
          | some xs=>
            simp only [ht,Pure.pure,Option.some.injEq] at h
            subst ms
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · exact ⟨hq,hb.1,Nat.mod_lt _ (by decide)⟩
            · exact ih hb.1 hb.2 ht z hz
      · contradiction

theorem push_valid {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {s:State} (p:Option Nat) {q d:Nat} (hq:q<n) (hd:d<4)
    {ms:List (Nat×Nat×Nat)} (h:pushPlan g s q d p=some ms) : MovesValid n ms :=
  pushAux_valid G p _ hq hd h

theorem canon_fold {n:Nat} {s:State} (H:Canon n s) {ms:List (Nat×Nat×Nat)} (h:MovesValid n ms) :
    Canon n (ms.foldl applyMove s) := by
  induction ms generalizing s with
  | nil=>exact H
  | cons z zs ih=>
    rcases z with ⟨a,b,h'⟩
    have hz:=h (a,b,h') (by simp)
    simp only [List.foldl_cons,applyMove]
    have H':Canon n (clear (write s b s.cells[a]!.id h') a):=canon_write (canon_write H hz.2.1 hz.2.2) hz.1 (by decide)
    exact ih H' (fun z hz=>h z (by simp [hz]))

theorem rel_fold {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {ms:List (Nat×Nat×Nat)} (h:MovesValid n ms) :
    Rel n off (ms.foldl applyMove s) ((relabel id off ms).foldl applyMove t) := by
  have hf:=fold_commutes H.2.2.1 (f:=id) (fun _ _ h=>h) (fun m hm=>⟨(h m hm).1,(h m hm).2.1⟩)
  refine ⟨canon_fold H.1 h,by simpa [fold_size] using H.2.1,⟨hf,?_,?_⟩⟩
  · rw [fold_player,fold_player];exact H.2.2.2.1
  · rw [fold_status,fold_status];exact H.2.2.2.2

theorem commit_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {ms:List (Nat×Nat×Nat)} (h:MovesValid n ms) :
    Rel n off (commitPush s ms) (commitPush t (relabel id off ms)) := by
  have HF:=rel_fold H (ms:=ms.reverse) (fun m hm=>h m (by simpa using hm))
  simpa [commitPush,relabel,applyMove,List.map_reverse] using HF

def EventValid (n:Nat) (ev:Event) : Prop :=
  (∀ q,ev.cell=some q→q<n) ∧ (∀ d,ev.port=some d→d<4)

theorem event_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') {p:Nat} {ev:Event}
    (he:EventValid n ev) :
    localPlanAgreement g g' s t id off p ev ∧
    ∀ q d ms,ev.cell=some q→ev.port=some d→pushPlan g s q d (some p)=some ms→MovesValid n ms := by
  constructor
  · exact ⟨fun q h=>related_id H.2.2 (he.1 q h),
      fun q d hq hd=>push_global H G (some p) (he.1 q hq) (he.2 d hd)⟩
  · intro q d ms hq hd Hm
    exact push_valid G (some p) (he.1 q hq) (he.2 d hd) Hm

theorem entry_valid {n:Nat} {g:Geometry} {s:State} {p:Nat} {ev:Event}
    (he:∀ q d ms,ev.cell=some q→ev.port=some d→pushPlan g s q d (some p)=some ms→MovesValid n ms)
    (a:Acc) (ha:MovesValid n a.2.2.1) :
    MovesValid n (stepAcc (planEntry g s p ev a)).2.2.1 := by
  unfold planEntry
  simp only [Id.run,bind,Pure.pure]
  split
  · exact ha
  · cases hc:ev.cell with
    | none=>simp [hc,stepAcc];exact ha
    | some q=>
      simp only [hc]
      split
      · exact ha
      · split
        · exact ha
        · cases hp:ev.port with
          | none=>simp [hp,stepAcc];exact ha
          | some d=>
            simp only [hp]
            cases hm:pushPlan g s q d (some p) with
            | none=>simp [hm,stepAcc];exact ha
            | some ms=>
              simp only [hm]
              split
              · exact ha
              · intro m hmem
                simp only [stepAcc,MProd.snd,MProd.fst,List.mem_append,List.mem_reverse] at hmem
                rcases hmem with h|h
                · exact ha m h
                · exact he q d ms hc hp hm m h

theorem loop_valid {n:Nat} {g:Geometry} {s:State} {p:Nat} {es:List Event}
    (he:∀ ev∈es,∀ q d ms,ev.cell=some q→ev.port=some d→pushPlan g s q d (some p)=some ms→MovesValid n ms)
    (a:Acc) (ha:MovesValid n a.2.2.1) :
    MovesValid n (planLoop g s p es a).2.2.1 := by
  induction es generalizing a with
  | nil=>exact ha
  | cons ev es ih=>
    have hx:=entry_valid (he ev (by simp)) a ha
    simp only [planLoop]
    cases hh:planEntry g s p ev a with
    | done b=>simpa [hh,stepAcc] using hx
    | yield b=>exact ih (fun e h=>he e (by simp [h])) b (by simpa [hh,stepAcc] using hx)

def GroupRel (n:Nat) (off:Nat→Nat) : Option (State×List Nat)→Option (State×List Nat)→Prop
  | none,none=>True
  | some (s,ms),some (t,ns)=>Rel n off s t ∧ ns=ms
  | _,_=>False

theorem group_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') {p:Nat} {es:List Event}
    (he:∀ ev∈es,EventValid n ev) :
    GroupRel n off (groupPush g s es p) (groupPush g' t (es.map (mapEvent id off)) p) := by
  have HA:=fun ev hm=>event_global H G (p:=p) (he ev hm)
  rw [groupPush_planned,groupPush_planned]
  unfold groupPlanned
  let a:Acc:=⟨none,[],[],[]⟩
  have hx:mapAcc id off a=a:=rfl
  have hl:=planLoop_commutes (f:=id) (fun _ _ h=>h) (fun ev hm=>(HA ev hm).1) a
  rw [hx] at hl
  simp only [id_eq] at hl
  change GroupRel n off
    (match (planLoop g s p es a).1 with
    | some out=>out
    | none=>some ((planLoop g s p es a).2.2.1.foldl applyMove s,(planLoop g s p es a).2.1))
    (match (planLoop g' t p (es.map (mapEvent id off)) a).1 with
    | some out=>out
    | none=>some ((planLoop g' t p (es.map (mapEvent id off)) a).2.2.1.foldl applyMove t,
                    (planLoop g' t p (es.map (mapEvent id off)) a).2.1))
  rw [hl]
  have hreg:=loop_valid (fun ev hm=>(HA ev hm).2) a (by simp [a,MovesValid])
  have hgood:=loop_no_success g s p es a (Or.inl rfl)
  generalize hab:planLoop g s p es a=b at hreg hgood ⊢
  rcases hgood with h|h
  · simp only [mapAcc,h,GroupRel,List.map_id]
    exact ⟨rel_fold H hreg,True.intro⟩
  · simp [mapAcc,h,GroupRel]

end HyperbolicBugma.RawGauge
