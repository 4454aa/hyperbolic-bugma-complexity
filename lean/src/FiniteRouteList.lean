import MetricDiscretization
namespace HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.MetricDiscretization
/-- An explicit list, including both endpoints, for successive integral parameters. -/
def steps {A : Type} (f : Nat→A) : Nat→Nat→List A
  | 0,i => [f i]
  | n+1,i => f i::steps f n (i+1)

theorem steps_length {A : Type} (f : Nat→A) (n i : Nat) :
    (steps f n i).length=n+1 := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp [steps,ih,Nat.add_comm]

theorem steps_member {A : Type} (f : Nat→A) (n i : Nat) {p : A}
    (h : p∈steps f n i) : ∃ j, i≤j ∧ j≤i+n ∧ p=f j := by
  induction n generalizing i with
  | zero=>
    simp [steps] at h
    exact ⟨i,by omega,by omega,h⟩
  | succ n ih=>
    simp only [steps,List.mem_cons] at h
    rcases h with he|he
    · exact ⟨i,by omega,by omega,he⟩
    · obtain ⟨j,hj,hjn,hp⟩:=ih (i+1) he
      exact ⟨j,by omega,by omega,hp⟩

theorem steps_route {A : Type} {E : A→A→Prop} (f : Nat→A) (n i : Nat)
    (h : ∀ j,i≤j→j<i+n→E (f j) (f (j+1))) :
    Route E (f i) (f (i+n)) (steps f n i) := by
  induction n generalizing i with
  | zero=>simpa [steps] using Route.single (edge:=E) (f i)
  | succ n ih=>
    have hh := ih (i+1) (fun j hj hjn=>h j (by omega) (by omega))
    have he : i+1+n=i+(n+1) := by omega
    rw [he] at hh
    exact Route.cons (h i (by omega) (by omega)) hh


end HyperbolicBugma.FiniteRouteList
