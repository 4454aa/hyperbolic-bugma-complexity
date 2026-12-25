import GroupActualBound

/-! Scratch storage of the actual simultaneous sweep loop. The number of
event groups is arbitrary but their total number of entries is conserved. -/
namespace HyperbolicBugma.SweepScratchBound
open HyperbolicBugma.FullRules HyperbolicBugma.FullState HyperbolicBugma.GroupActualBound
abbrev SweepAcc (n : Nat) := MProd (Option (Option (State n × List (Fin n)))) (MProd (List (Event n)) (MProd (List (Fin n)) (State n)))

def occupied {n : Nat} (s : State n) (a : Fin n) (ev : Event n) : Bool :=
  match ev.cell with
  | none => false
  | some q => q != a && idAt s q != 0

def entry {n : Nat} (g : Geometry n) (a : Fin n) (group : List (Event n)) (r : SweepAcc n) :
    ForInStep (SweepAcc n) := Id.run do
  let active := r.snd.fst
  let moved := r.snd.snd.fst
  let t := r.snd.snd.snd
  let some first := group.head? | return .yield ⟨none,active,moved,t⟩
  let some (s',pushed) := groupPush g t group a | return .done ⟨some none,active,moved,t⟩
  let moved := moved++pushed
  let active := active.filter (fun ev=>ev.rankEnd≥first.rank) ++ group
  if active.any (occupied s' a) then return .done ⟨some none,active,moved,s'⟩
  return .yield ⟨none,active,moved,s'⟩

def loop {n : Nat} (g : Geometry n) (a : Fin n) : List (List (Event n)) → SweepAcc n → SweepAcc n
  | [],r => r
  | group::groups,r =>
    match entry g a group r with
    | .done s => s
    | .yield s => loop g a groups s

theorem loop_eq {n : Nat} (g : Geometry n) (a : Fin n) (groups : List (List (Event n))) (r : SweepAcc n) :
    (forIn (m:=Id) groups r (entry g a))=loop g a groups r := by
  induction groups generalizing r with
  | nil => rfl
  | cons es gs ih =>
    rw [List.forIn_cons,loop]
    cases he : entry g a es r with
    | done b => rfl
    | yield b => exact ih b

def sweepPlanned {n : Nat} (g : Geometry n) (s : State n) (a b : Fin n)
    (es : List (Event n)) : Option (State n × List (Fin n)) :=
  let r := loop g a (eventGroups es) ⟨none,[],[],s⟩
  match r.1 with
  | none => if idAt r.snd.snd.snd b != 0 then none else some (r.snd.snd.snd,r.snd.snd.fst)
  | some out => out

theorem sweepApply_eq_planned {n : Nat} (g : Geometry n) (s : State n) (a b : Fin n)
    (es : List (Event n)) : sweepApply g s a b es=sweepPlanned g s a b es := by
  unfold sweepApply sweepPlanned
  rw [←loop_eq]
  simp only [Id.run,bind,Pure.pure]
  have he : (fun (group : List (Event n)) (r : SweepAcc n) =>
      sweepApply.match_3 (fun _ => ForInStep (SweepAcc n)) group.head?
       (fun first => sweepApply.match_2 (fun _ => ForInStep (SweepAcc n))
        (groupPush g r.snd.snd.snd group a)
        (fun s' pushed =>
          if ((List.filter (fun ev => decide (ev.rankEnd ≥ first.rank)) r.snd.fst ++ group).any fun ev =>
              sweepApply.match_1 (fun _ => Bool) ev.cell (fun _ => false) (fun q => q != a && idAt s' q != 0)) = true then
            ForInStep.done ⟨some none,List.filter (fun ev=>decide (ev.rankEnd≥first.rank)) r.snd.fst++group,r.snd.snd.fst++pushed,s'⟩
          else
            ForInStep.yield ⟨none,List.filter (fun ev=>decide (ev.rankEnd≥first.rank)) r.snd.fst++group,r.snd.snd.fst++pushed,s'⟩)
        (fun _ => ForInStep.done ⟨some none,r.snd.fst,r.snd.snd.fst,r.snd.snd.snd⟩))
       (fun _ => ForInStep.yield ⟨none,r.snd.fst,r.snd.snd.fst,r.snd.snd.snd⟩)) = entry g a := by
    funext group r
    unfold entry occupied
    simp only [Id.run,bind,Pure.pure]
    cases hh : group.head? with
    | none => simp [hh]
    | some first =>
      simp only [hh]
      cases hs : groupPush g r.snd.snd.snd group a with
      | none => simp [hs]
      | some v =>
        rcases v with ⟨t,ms⟩
        have hc : (fun ev : Event n => sweepApply.match_1 (fun _ => Bool) ev.cell (fun _ => false) (fun q => q != a && idAt t q != 0)) = occupied t a := by
          funext ev
          unfold occupied
          cases ev.cell <;> rfl
        simp only [hs] 
        change (if ((r.snd.fst.filter (fun ev=>ev.rankEnd≥first.rank)++group).any
            (fun ev : Event n => sweepApply.match_1 (fun _ => Bool) ev.cell (fun _ => false) (fun q => q != a && idAt t q != 0))) = true then
          ForInStep.done (⟨some none,r.snd.fst.filter (fun ev=>ev.rankEnd≥first.rank)++group,r.snd.snd.fst++ms,t⟩ : SweepAcc n)
        else ForInStep.yield (⟨none,r.snd.fst.filter (fun ev=>ev.rankEnd≥first.rank)++group,r.snd.snd.fst++ms,t⟩ : SweepAcc n)) = _
        rw [hc]
        rfl

  erw [he]
  generalize hr : (forIn (m:=Id) (eventGroups es) (⟨none,[],[],s⟩ : SweepAcc n) (entry g a)) = r
  rcases r with ⟨tag,active,moved,t⟩
  cases tag <;> rfl

def count {n : Nat} : List (List (Event n)) → Nat
  | [] => 0
  | es::gs => es.length+count gs

theorem count_map_rev {n : Nat} (gs : List (List (Event n))) :
    count (gs.map List.reverse)=count gs := by
  induction gs with
  | nil => rfl
  | cons es gs ih => simp [count,ih]

theorem count_append {n : Nat} (xs ys : List (List (Event n))) :
    count (xs++ys)=count xs+count ys := by
  induction xs with
  | nil => simp [count]
  | cons es gs ih => simp [count,ih,Nat.add_assoc]

theorem count_rev {n : Nat} (gs : List (List (Event n))) :
    count gs.reverse=count gs := by
  induction gs with
  | nil => rfl
  | cons es gs ih => simp [count,count_append,ih,Nat.add_comm]

def groupInsert {n : Nat} (gs : List (List (Event n))) (x : Event n) : List (List (Event n)) :=
  match gs with
  | []=>[[x]]
  | []::rest=>[x]::rest
  | (e::es)::rest=>if e.rank==x.rank then (x::e::es)::rest else [x]::gs

theorem groupInsert_count {n : Nat} (gs : List (List (Event n))) (x : Event n) :
    count (groupInsert gs x)=count gs+1 := by
  cases gs with
  | nil => rfl
  | cons es gs =>
    cases es with
    | nil => simp [groupInsert,count,Nat.add_comm]
    | cons e es =>
      by_cases h : (e.rank == x.rank) = true
      · simp [groupInsert,h,count]; omega
      · simp [groupInsert,h,count]; omega

theorem groupFold_count {n : Nat} (es : List (Event n)) (gs : List (List (Event n))) :
    count (es.foldl groupInsert gs)=count gs+es.length := by
  induction es generalizing gs with
  | nil => simp
  | cons e es ih => simp [List.foldl_cons,ih,groupInsert_count]; omega

theorem grouping_preserves_count {n : Nat} (es : List (Event n)) :
    count (eventGroups es)=es.length := by
  unfold eventGroups
  rw [count_map_rev,count_rev]
  change count (es.foldl groupInsert [])=es.length
  simpa [count] using groupFold_count es []

def summary {n : Nat} : ForInStep (SweepAcc n) → SweepAcc n
  | .done r=>r | .yield r=>r

def scratchBound {n : Nat} (r s : SweepAcc n) (k : Nat) : Prop :=
  s.snd.fst.length≤r.snd.fst.length+k ∧ s.snd.snd.fst.length≤r.snd.snd.fst.length+k*(n+1)

theorem scratchBound_refl {n : Nat} (s : SweepAcc n) (k : Nat) : scratchBound s s k := by
  unfold scratchBound; omega

theorem scratchBound_trans {n : Nat} {r s t : SweepAcc n} {k j : Nat}
    (h : scratchBound r s k) (h' : scratchBound s t j) : scratchBound r t (k+j) := by
  unfold scratchBound at *
  simp only [Nat.add_mul] at *
  omega

theorem entry_bound {n : Nat} (g : Geometry n) (a : Fin n) (group : List (Event n)) (r : SweepAcc n) :
    scratchBound r (summary (entry g a group r)) group.length := by
  unfold entry
  simp only [Id.run,bind,Pure.pure]
  cases h : group.head? with
  | none => simp [h,summary,scratchBound]
  | some first =>
    simp only [h]
    cases hp : groupPush g r.snd.snd.snd group a with
    | none => simp [hp,summary,scratchBound]
    | some v =>
      obtain ⟨s,ps⟩ := v
      simp only [hp]
      have H := actualGroup_moved_bound g _ group a hp
      have H' := List.length_filter_le (p := fun ev=>decide (ev.rankEnd≥first.rank)) r.snd.fst
      split <;> simp only [summary,scratchBound,List.length_append,MProd.snd,MProd.fst] <;> omega

theorem sweepLoop_bound {n : Nat} (g : Geometry n) (a : Fin n)
    (groups : List (List (Event n))) (r : SweepAcc n) :
    scratchBound r (loop g a groups r) (count groups) := by
  induction groups generalizing r with
  | nil => exact scratchBound_refl _ _
  | cons es gs ih =>
    have h := entry_bound g a es r
    unfold loop
    cases he : entry g a es r with
    | done b =>
      have H : scratchBound r b es.length := by simpa [he,summary] using h
      change scratchBound r b (es.length+count gs)
      unfold scratchBound at H ⊢
      have hh := Nat.mul_le_mul_right (n+1) (show es.length≤es.length+count gs by omega)
      omega
    | yield b =>
      have H : scratchBound r b es.length := by simpa [he,summary] using h
      exact scratchBound_trans H (ih b)

theorem entry_tag {n : Nat} (g : Geometry n) (a : Fin n) (group : List (Event n)) (r : SweepAcc n) :
    (summary (entry g a group r)).1=none ∨ (summary (entry g a group r)).1=some none := by
  unfold entry
  simp only [Id.run,bind,Pure.pure]
  cases h : group.head? with
  | none => exact Or.inl rfl
  | some first =>
    simp only [h]
    cases he : groupPush g r.snd.snd.snd group a with
    | none => exact Or.inr rfl
    | some v =>
      obtain ⟨s,ms⟩ := v
      simp only [he]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

theorem loop_tag {n : Nat} (g : Geometry n) (a : Fin n) (groups : List (List (Event n))) (r : SweepAcc n)
    (h : r.1=none ∨ r.1=some none) :
    (loop g a groups r).1=none ∨ (loop g a groups r).1=some none := by
  induction groups generalizing r with
  | nil => exact h
  | cons es gs ih =>
    have H := entry_tag g a es r
    unfold loop
    cases he : entry g a es r with
    | done b => simpa [he,summary] using H
    | yield b => exact ih b (by simpa [he,summary] using H)

theorem sweepApply_moved_bound {n : Nat} (g : Geometry n) (s : State n) (a b : Fin n)
    (es : List (Event n)) {t : State n} {ms : List (Fin n)}
    (h : sweepApply g s a b es=some (t,ms)) : ms.length≤es.length*(n+1) := by
  rw [sweepApply_eq_planned] at h
  unfold sweepPlanned at h
  let r := loop g a (eventGroups es) (⟨none,[],[],s⟩ : SweepAcc n)
  change (match r.1 with
    | none=>if idAt r.snd.snd.snd b  !=  0 then none else some (r.snd.snd.snd,r.snd.snd.fst)
    | some out=>out) = some (t,ms) at h
  have H := loop_tag g a (eventGroups es) (⟨none,[],[],s⟩ : SweepAcc n) (Or.inl rfl)
  change r.1=none ∨ r.1=some none at H
  rcases H with H|H
  · rw [H] at h
    by_cases hb : (idAt r.snd.snd.snd b != 0) = true
    · simp [hb] at h
    · have hh : r.snd.snd.fst=ms := by
        simp [hb] at h
        exact h.2
      have Hb := sweepLoop_bound g a (eventGroups es) (⟨none,[],[],s⟩ : SweepAcc n)
      change scratchBound ⟨none,[],[],s⟩ r (count (eventGroups es)) at Hb
      rw [grouping_preserves_count] at Hb
      simpa [hh] using Hb.2
  · simp [H] at h

end HyperbolicBugma.SweepScratchBound
