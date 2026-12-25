import RadicalPayload

namespace HyperbolicBugma.ContactLedger
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.AlgebraPayload HyperbolicBugma.RadicalPayload HyperbolicBugma.ContactBound

def allRoots (M : Nat) (rs : List Root) : Prop :=
  ∀ r∈rs, rootBound M r

def intervals (M : Nat) (rs : List (Root × Root)) : Prop :=
  ∀ r∈rs, rootBound M r.1 ∧ rootBound M r.2

theorem rootBound_mono {M N : Nat} {r : Root} (hm : M≤N) (h : rootBound M r) :
    rootBound N r :=
  ⟨Nat.le_trans h.1 hm,Nat.le_trans h.2.1 hm,Nat.le_trans h.2.2.1 hm,h.2.2.2⟩

theorem sort_fold_payload (M : Nat) (xs rev : List Root)
    (hx : allRoots M xs) (hr : allRoots M rev) :
    allRoots M (xs.foldl (fun (rev : List Root) r =>
      match rev with | []=>[r] | a::_=>if cmp a r=0 then rev else r::rev) rev) := by
  induction xs generalizing rev with
  | nil => exact hr
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have ha := hx a (List.mem_cons_self ..)
    have ht : allRoots M xs := by intro x hm; exact hx x (List.mem_cons_of_mem a hm)
    cases rev with
    | nil =>
      apply ih _ ht
      intro x hm
      simp at hm
      subst x
      exact ha
    | cons r rs =>
      by_cases he : cmp r a=0
      · simp only [he,if_true]
        exact ih _ ht hr
      · simp only [he,if_false]
        apply ih _ ht
        intro x hm
        rcases List.mem_cons.mp hm with hh|hh
        · subst x; exact ha
        · exact hr x hh

theorem sortRoots_payload (M : Nat) (xs : List Root) (hx : allRoots M xs) :
    allRoots M (sortRoots xs) := by
  unfold sortRoots
  intro r hm
  rw [List.mem_reverse] at hm
  apply sort_fold_payload M (xs.mergeSort (fun a b=>cmp a b≤0)) [] _ (by intro x hm; simp at hm) r hm
  intro x he
  exact hx x (List.mem_mergeSort.mp he)

theorem cuts_payload (F : Frame) (k : Nat) :
    allRoots (rootBudget (contactBudget F k)) (cutsOf F k) := by
  unfold cutsOf
  apply sortRoots_payload
  intro r h
  rcases List.mem_append.mp h with h|h
  · have hM : 3≤rootBudget (contactBudget F k) := by unfold rootBudget; omega
    simp at h
    rcases h with h|h
    · subst r; exact rootBound_mono hM (by unfold rootBound; decide : rootBound 3 zeroRoot)
    · subst r; exact rootBound_mono hM (by unfold rootBound; decide : rootBound 3 endRoot)
  · have hm := (List.mem_filter.mp h).1
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hm
    exact roots_bound (contactPolys_bound F k p hp) hr

theorem appendInterval_payload {M : Nat} {out : List (Root×Root)} {a b : Root}
    (ho : intervals M out) (ha : rootBound M a) (hb : rootBound M b) :
    intervals M (appendInterval out a b) := by
  cases out with
  | nil =>
    intro x hm
    simp [appendInterval] at hm
    subst x; exact ⟨ha,hb⟩
  | cons x xs =>
    rcases x with ⟨u,v⟩
    have huv := ho (u,v) (List.mem_cons_self ..)
    have ht : intervals M xs := by intro r hr; exact ho r (List.mem_cons_of_mem _ hr)
    simp only [appendInterval]
    split
    · intro r hr
      rcases List.mem_cons.mp hr with hr|hr
      · subst r
        constructor
        · exact huv.1
        · split
          · exact hb
          · exact huv.2
      · exact ht r hr
    · intro r hr
      rcases List.mem_cons.mp hr with hr|hr
      · subst r; exact ⟨ha,hb⟩
      · exact ho r hr

theorem contactStep_payload (M : Nat) (ps : List Poly) (cuts : List Root) (i : Nat)
    (hi : i<cuts.length) (out : List (Root×Root))
    (hc : allRoots M cuts) (ho : intervals M out) :
    intervals M (contactStep ps cuts i out) := by
  have hcur : rootBound M cuts[i]! := by
    rw [getElem!_pos cuts i hi]
    exact hc _ (List.getElem_mem hi)
  unfold contactStep
  simp only [Id.run,bind,Pure.pure]
  split
  · have H := appendInterval_payload ho hcur hcur
    cases hz : cuts[i+1]? with
    | none => exact H
    | some z =>
      simp only [hz]
      split
      · exact appendInterval_payload H hcur (hc z (List.getElem?_mem hz))
      · exact H
  · cases hz : cuts[i+1]? with
    | none => exact ho
    | some z =>
      simp only [hz]
      split
      · exact appendInterval_payload ho hcur (hc z (List.getElem?_mem hz))
      · exact ho

theorem contactFold_payload (M : Nat) (ps : List Poly) (cuts : List Root)
    (is : List Nat) (out : List (Root×Root))
    (hi : ∀ i∈is, i<cuts.length) (hc : allRoots M cuts) (ho : intervals M out) :
    intervals M (contactFold ps cuts is out) := by
  induction is generalizing out with
  | nil => exact ho
  | cons i is ih =>
    simp only [contactFold,List.foldl_cons]
    exact ih _ (fun j hj=>hi j (List.mem_cons_of_mem i hj)) (contactStep_payload M ps cuts i (hi i (List.mem_cons_self ..)) out hc ho)

theorem contact_roots_payload (F : Frame) (k : Nat) :
    intervals (rootBudget (contactBudget F k)) (exactContact F k) := by
  rw [exactContact_fold]
  intro r hm
  rw [List.mem_reverse] at hm
  exact contactFold_payload _ _ _ _ _ (fun i hi=>List.mem_range.mp hi) (cuts_payload F k) (by intro r hm; simp at hm) r hm

end HyperbolicBugma.ContactLedger
