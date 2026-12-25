import ExactVoronoi

namespace HyperbolicBugma.FieldMin
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi

theorem sub_add_sub (a b c : Phi) : (a.sub b).add (b.sub c)=a.sub c := by
  apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega

theorem compare_total (a b : Phi) : NN (a.sub b) ∨ NN (b.sub a) := by
  by_cases h : (a.sub b).positive=true
  · exact Or.inl (Or.inr h)
  · have hf : (a.sub b).positive=false := by cases h':(a.sub b).positive <;> simp_all
    exact Or.inr (nn_sub_from_not_greater hf)

theorem compare_trans {a b c : Phi} (h1 : NN (a.sub b)) (h2 : NN (b.sub c)) : NN (a.sub c) := by
  rw [←sub_add_sub a b c]; exact nn_add h1 h2

theorem compare_refl (a : Phi) : NN (a.sub a) := by
  left; apply phi_ext <;> simp [Phi.sub,Phi.zero]

theorem list_min {A : Type} (f : A→Phi) (xs : List A) (hne : xs≠[]) :
    ∃ x∈xs, ∀ y∈xs, NN ((f y).sub (f x)) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : xs=[]
    · subst xs
      refine ⟨a,by simp,?_⟩
      intro y hy
      have he : y=a := by simpa using hy
      subst y
      exact compare_refl _
    · obtain ⟨b,hb,hm⟩:=ih h
      rcases compare_total (f a) (f b) with hab|hba
      · exact ⟨b,by simp [hb],fun y hy=>by
          rcases List.mem_cons.mp hy with rfl|hy
          · exact hab
          · exact hm _ hy⟩
      · exact ⟨a,by simp,fun y hy=>by
          rcases List.mem_cons.mp hy with rfl|hy
          · exact compare_refl _
          · exact compare_trans (hm _ hy) hba⟩

end HyperbolicBugma.FieldMin
