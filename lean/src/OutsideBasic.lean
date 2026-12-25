import GroupActual
import FinishFrame

namespace HyperbolicBugma.OutsideBasic
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame HyperbolicBugma.SweepFrame
open HyperbolicBugma.FinishFrame

/-- Every cell outside the active region is unchanged, and the board
    retains its exact size. This is stronger than equality of logical bits. -/
def Outside (R : Nat→Prop) (s t : State) : Prop :=
  t.cells.size=s.cells.size ∧
    ∀ i, i<s.cells.size → ¬R i → t.cells[i]! = s.cells[i]!

theorem refl (R : Nat→Prop) (s : State) : Outside R s s := ⟨rfl,fun _ _ _=>rfl⟩

theorem trans {R : Nat→Prop} {s t u : State} (h : Outside R s t) (k : Outside R t u) :
    Outside R s u :=
  ⟨k.1.trans h.1,fun i hi hr=>(k.2 i (h.1.symm ▸ hi) hr).trans (h.2 i hi hr)⟩

theorem player_update (R : Nat→Prop) (s : State) (p : Nat) :
    Outside R s {s with player:=p} := refl R s

theorem status_update (R : Nat→Prop) (s : State) (st : Nat) :
    Outside R s {s with status:=st} := refl R s

theorem write_preserves {R : Nat→Prop} {s : State} {p id h : Nat} (hp : R p) :
    Outside R s (write s p id h) := by
  refine ⟨write_size _ _ _ _,?_⟩
  intro i hi hr
  exact write_outside hi (fun he=>hr (he ▸ hp))

theorem clear_preserves {R : Nat→Prop} {s : State} {p : Nat} (hp : R p) :
    Outside R s (clear s p) := write_preserves hp

theorem fold_preserves {R : Nat→Prop} {s : State} {ms : List (Nat×Nat×Nat)}
    (hm : movesIn R ms) : Outside R s (ms.foldl applyMove s) := by
  refine ⟨fold_size _ _,?_⟩
  intro i hi hr
  exact fold_outside hi (fun m h => ⟨fun he=>hr (he ▸ (hm m h).1),fun he=>hr (he ▸ (hm m h).2)⟩)

theorem commit_preserves {R : Nat→Prop} {s : State} {ms : List (Nat×Nat×Nat)}
    (hm : movesIn R ms) : Outside R s (commitPush s ms) := by
  refine ⟨commit_size _ _,?_⟩
  intro i hi hr
  exact commit_outside hi (fun m h=>⟨fun he=>hr (he ▸ (hm m h).1),fun he=>hr (he ▸ (hm m h).2)⟩)

/-- All successful plans actually consumed by a simultaneous contact
    group are inside the protected region. Its real execution cannot
    touch any remote inventory cell. -/
theorem group_preserves {R : Nat→Prop} {g : Geometry} {s t : State}
    {es : List Event} {p : Nat} {pushed : List Nat}
    (hreg : ∀ ev∈es, plansIn R g s p ev)
    (h : groupPush g s es p=some (t,pushed)) : Outside R s t := by
  rw [groupPush_planned] at h
  unfold groupPlanned at h
  let a : Acc := ⟨none,[],[],[]⟩
  have hr := loop_in hreg a (by simp [a,movesIn])
  have hgood := loop_no_success g s p es a (Or.inl rfl)
  change (match (planLoop g s p es a).1 with
    | some out => out
    | none => some ((planLoop g s p es a).2.2.1.foldl applyMove s,(planLoop g s p es a).2.1))=some (t,pushed) at h
  generalize ha : planLoop g s p es a=z at hr hgood h
  rcases hgood with hn|hn
  · simp only [hn,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    exact fold_preserves hr
  · simp [hn] at h

theorem group_player {g : Geometry} {s t : State}
    {es : List Event} {p : Nat} {pushed : List Nat}
    (h : groupPush g s es p=some (t,pushed)) : t.player=s.player := by
  rw [groupPush_planned] at h
  unfold groupPlanned at h
  let a : Acc := ⟨none,[],[],[]⟩
  have hg := loop_no_success g s p es a (Or.inl rfl)
  change (match (planLoop g s p es a).1 with
    | some out=>out
    | none=>some ((planLoop g s p es a).2.2.1.foldl applyMove s,(planLoop g s p es a).2.1))=some (t,pushed) at h
  generalize ha : planLoop g s p es a=z at hg h
  rcases hg with h0|h0
  · simp only [h0,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    exact fold_player _ _
  · simp [h0] at h

/-- Damage changes at most the last cell in the actually read support scan
    and its supported entity. Both are explicitly included. -/
theorem damage_preserves {R : Nat→Prop} {g : Geometry} {s : State} {p : Nat}
    (hp : R p) (hscan : ∀ q∈scan g s p,R q.1) :
    Outside R s (damage g s p) := by
  unfold damage
  cases hh : (scan g s p).head? with
  | none => simpa [hh] using refl R s
  | some a =>
    rcases a with ⟨a,ah,first⟩
    cases hl : (scan g s p).getLast? with
    | none => simpa [hh,hl] using refl R s
    | some last =>
      rcases last with ⟨q,h,id⟩
      have hm : (q,h,id)∈scan g s p := by
        apply List.mem_of_mem_getLast?
        simp [hl]
      have hq := hscan (q,h,id) hm
      simp only [hh,hl]
      split
      · exact refl R s
      · split
        · exact write_preserves hq
        · split
          · split
            · exact trans (clear_preserves hq) (trans (clear_preserves hp) (status_update R _ _))
            · exact trans (clear_preserves hq) (clear_preserves hp)
          · exact clear_preserves hq

theorem damage_player (g : Geometry) (s : State) (p : Nat) :
    (damage g s p).player=s.player := by
  unfold damage
  cases hh : (scan g s p).head? with
  | none => simp [hh]
  | some a =>
    rcases a with ⟨a,ah,first⟩
    cases hl : (scan g s p).getLast? with
    | none => simp [hh,hl]
    | some b =>
      rcases b with ⟨q,h,id⟩
      simp only [hh,hl]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl

/-- Before the goal branch is entered, all live enemies have protected
    support. Global settlement can then affect only the local player,
    never a parked inventory or the distant enemy. -/
theorem finish_preserves {R : Nat→Prop} {g : Geometry} {s : State}
    (h : allSupported g s (allIndices s)) (hp : R s.player) :
    Outside R s (finish g s) := by
  rw [finish_supported g s h]
  split
  · exact status_update R s _
  · split
    · exact trans (clear_preserves hp) (status_update R _ _)
    · split
      · exact status_update R s _
      · exact refl R s

end HyperbolicBugma.OutsideBasic
