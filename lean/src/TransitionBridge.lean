import TransitionLocal
namespace HyperbolicBugma.TransitionFrame
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame (heading relabel)
open HyperbolicBugma.ScanFrame (relabelHearts)

def beginPush (g : Geometry) (s : State) (q td : Nat) : Option State :=
  if heart s.cells[q]!.id then (pushPlan g s q td).map (commitPush s) else some s

def transitionMod (g : Geometry) (s : State) (d : Nat) : Except String (Option State) :=
  if s.status != 0 || d≥4 then .ok none else
  match step g s.player ((s.cells[s.player]!.h+d)%4) with
  | none=>.ok none
  | some (q,td)=>match beginPush g s q td with
    | none=>.ok none
    | some t=>afterPush g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

theorem transition_mod (g : Geometry) (s : State) (d : Nat) : transition g s d=transitionMod g s d := by
  rw [transition_eq]
  unfold transitionSplit transitionMod
  by_cases hs : (s.status != 0 || decide (d≥4))=true
  · simp [hs,Pure.pure,Except.pure]
  · simp only [hs,if_false]
    cases he : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,td⟩
      by_cases hp : heart s.cells[q]!.id=true
      · simp [he,hp,beginPush,bind,Except.bind,Pure.pure,Except.pure]
        cases hm : pushPlan g s q td with
        | none=>rfl
        | some ms=>simp [afterPush,bind,Except.bind,Pure.pure,Except.pure]
      · simp [he,hp,beginPush,afterPush,bind,Except.bind,Pure.pure,Except.pure]

def initialPushRel (R : Nat→Prop) (f off : Nat→Nat) : Option State→Option State→Prop
  | none,none=>True
  | some s,some t=>related R f off s t
  | _,_=>False

theorem beginPush_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {s t : State} {q td : Nat} (hf : ∀ x y,f x=f y→x=y) (hm : related R f off s t) (hq : R q)
    (hpush : pushPlan g' t (f q) (heading off q td)=(pushPlan g s q td).map (relabel f off))
    (hpaths : ∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1 ∧ R m.2.1) :
    initialPushRel R f off (beginPush g s q td) (beginPush g' t (f q) (heading off q td)) := by
  have hi : t.cells[f q]!.id=s.cells[q]!.id := by simp [(hm.1 q hq).2.2,mapEntity]
  have hinj : injectOn R f := fun _ _ he=>hf _ _ he
  unfold beginPush
  rw [hi]
  by_cases hh : heart s.cells[q]!.id=true
  · simp only [hh,if_true,hpush]
    cases hs : pushPlan g s q td with
    | none=>trivial
    | some ms=>
      have h := commit_commutes hm.1 hinj (hpaths ms hs)
      have hps : (commitPush s ms).player=s.player := HyperbolicBugma.SweepFrame.fold_player s ms.reverse
      have hpt : (commitPush t (relabel f off ms)).player=t.player := HyperbolicBugma.SweepFrame.fold_player t (relabel f off ms).reverse
      have hss : (commitPush s ms).status=s.status := HyperbolicBugma.SweepFrame.fold_status s ms.reverse
      have hst : (commitPush t (relabel f off ms)).status=t.status := HyperbolicBugma.SweepFrame.fold_status t (relabel f off ms).reverse
      exact ⟨h,by rw [hpt,hps]; exact hm.2.1,by rw [hst,hss]; exact hm.2.2⟩
  · simp only [hh,if_false]; exact hm

/-- Local-frame equivalence for a complete raw input under explicit consumed
geometry contracts. All branches of the production transition definition
are used, including refusal, push, attack, carrying and final settlement. -/
theorem transition_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry}
    {s t : State} {d : Nat} (hf : ∀ x y,f x=f y→x=y) (hm : related R f off s t)
    (hp : R s.player) (hplayer : s.cells[s.player]!.id=1)
    (hstep : step g' (f s.player) ((heading off s.player s.cells[s.player]!.h+d)%4)=
      (step g s.player ((s.cells[s.player]!.h+d)%4)).map (fun (q,td)=>(f q,heading off q td)))
    (hscan : scan g' t (f s.player)=relabelHearts f (heading off) (scan g s s.player))
    (hcontract : ∀ q td,step g s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)→
      R q ∧ td<4 ∧
      (pushPlan g' t (f q) (heading off q td)=(pushPlan g s q td).map (relabel f off)) ∧
      (∀ ms,pushPlan g s q td=some ms→∀ m∈ms,R m.1 ∧ R m.2.1) ∧
      (∀ a b,related R f off a b→∀ x,x=s.player∨x=q→related R f off (damage g a x) (damage g' b (f x))) ∧
      (∀ a b,related R f off a b→related R f off (finish g a) (finish g' b)) ∧
      (∀ k∈List.range' 0 (scan g s s.player).length,∀ r u,carryAccRel R f off r u→
        carryStepRel R f off (carryEntry g s.player ((s.cells[s.player]!.h+d)%4) s.cells[s.player]!.h d
          (scan g s s.player) (ray g q ((td+4-d)%4)) k r)
          (carryEntry g' (f s.player) ((heading off s.player s.cells[s.player]!.h+d)%4) (heading off s.player s.cells[s.player]!.h) d
           (relabelHearts f (heading off) (scan g s s.player)) (ray g' (f q) (heading off q ((td+4-d)%4))) k u))) :
    transitionResultRel R f off (transition g s d) (transition g' t d) := by
  have hhead : t.cells[f s.player]!.h=heading off s.player s.cells[s.player]!.h := by
    simp [(hm.1 s.player hp).2.2,mapEntity,hplayer]
  rw [transition_mod,transition_mod]
  unfold transitionMod
  rw [hm.2.1,hm.2.2,hhead,hstep,hscan]
  by_cases hs : (s.status != 0 || decide (d≥4))=true
  · simp [hs,transitionResultRel]
  · have hd : d<4 := by simp at hs; omega
    simp only [hs,if_false]
    cases he : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>trivial
    | some z=>
      rcases z with ⟨q,td⟩
      obtain ⟨hq,htd,hpush,hpaths,hdmg,hfin,hcarry⟩ := hcontract q td he
      have hinit := beginPush_commutes hf hm hq hpush hpaths
      simp only [Option.map_some,Bool.false_eq_true,if_false]
      cases hi : beginPush g s q td with
      | none=>
        cases hj : beginPush g' t (f q) (heading off q td) with
        | none=>simp [hi,hj,transitionResultRel]
        | some b=>simp [hi,hj,initialPushRel] at hinit
      | some a=>
        cases hj : beginPush g' t (f q) (heading off q td) with
        | none=>simp [hi,hj,initialPushRel] at hinit
        | some b=>
          have hrel : related R f off a b := by simpa [hi,hj,initialPushRel] using hinit
          simpa [hi,hj] using afterPush_commutes hf hrel hp hq hd htd hdmg hfin hcarry

end HyperbolicBugma.TransitionFrame
