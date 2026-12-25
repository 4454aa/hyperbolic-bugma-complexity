import ActualNearest

namespace HyperbolicBugma.ComputableNearest
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ExactVoronoi HyperbolicBugma.FieldMin
open HyperbolicBugma.ActualNearest HyperbolicBugma.BoundedCenterSearch

/-- One exact comparison per candidate, with a deterministic first
    minimum tie-break; no classical choice in the actual search. -/
def minimum {A : Type} (f : A→Phi) : List A→Option A
  | []=>none
  | a::as=>
      match minimum f as with
      | none=>some a
      | some b=>if ((f a).sub (f b)).positive then some b else some a

theorem minimum_none {A : Type} (f : A→Phi) (xs : List A) :
    minimum f xs=none ↔ xs=[] := by
  cases xs with
  | nil=>simp [minimum]
  | cons a as=>
    unfold minimum
    split
    · simp
    · split <;> simp

theorem minimum_spec {A : Type} (f : A→Phi) {xs : List A} {x : A}
    (h : minimum f xs=some x) : x∈xs ∧ ∀ y∈xs, NN ((f y).sub (f x)) := by
  induction xs generalizing x with
  | nil=>simp [minimum] at h
  | cons a as ih=>
    cases he : minimum f as with
    | none=>
      have hnil:as=[] := (minimum_none f as).mp he
      subst as
      simp [minimum] at h
      subst x
      refine ⟨by simp,?_⟩
      intro y hy
      have hya : y=a := by simpa using hy
      subst y; exact compare_refl _
    | some b=>
      obtain ⟨hb,hmin⟩:=ih he
      unfold minimum at h
      rw [he] at h
      by_cases hpos : ((f a).sub (f b)).positive=true
      · simp [hpos] at h
        subst x
        refine ⟨by simp [hb],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Or.inr hpos
        · exact hmin y hy
      · simp [hpos] at h
        subst x
        refine ⟨by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact compare_refl _
        · have hfalse : ((f a).sub (f b)).positive=false := by cases hh:((f a).sub (f b)).positive <;> simp_all
          exact compare_trans (hmin y hy) (nn_sub_from_not_greater hfalse)

def select (p : Vec) : Option Vec := minimum (fun v=>dot p v) (candidates (cutoff p))

/-- The code scans the polynomial-cardinality exact candidate list and
    returns a minimum, including the explicit origin comparison. -/
theorem select_exists (p : Vec) : ∃ v,select p=some v ∧
    v∈candidates (cutoff p) ∧ NN (p.k.sub (dot p v)) ∧
      ∀ u∈candidates (cutoff p), NN ((dot p u).sub (dot p v)) := by
  cases he : select p with
  | none=>
    have hz := (minimum_none (fun v=>dot p v) (candidates (cutoff p))).mp he
    have hm:=cutoff_one p
    rw [hz] at hm; simp at hm
  | some v=>
    have hh:=minimum_spec (fun v=>dot p v) he
    have h0:=hh.2 _ (cutoff_one p)
    dsimp only at h0
    rw [dot_unit_right] at h0
    exact ⟨v,rfl,hh.1,h0,hh.2⟩

end HyperbolicBugma.ComputableNearest
