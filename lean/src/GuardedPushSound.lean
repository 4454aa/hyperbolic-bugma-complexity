import GuardedPush
namespace HyperbolicBugma.GuardedPush
open HyperbolicBugma.Game

theorem read_root {R : Nat→Bool} {g : Geometry} {s : State} {p : Option Nat}
    {fuel q d : Nat} (hc : pushReadCheck R g s p fuel q d=true) :
    R q=true := by
  cases fuel with
  | zero=>simp [pushReadCheck] at hc
  | succ k=>
    simp only [pushReadCheck,Bool.and_eq_true] at hc
    exact hc.1.1.1

theorem plan_support {R : Nat→Bool} {g : Geometry} {s : State} {p : Option Nat}
    {fuel q d : Nat} {ms : List (Nat×Nat×Nat)}
    (hc : pushReadCheck R g s p fuel q d=true)
    (hs : pushPlanAux g s p fuel q d=some ms) :
    ∀ z∈ms,R z.1=true ∧ R z.2.1=true := by
  induction fuel generalizing q d ms with
  | zero=>simp [pushReadCheck] at hc
  | succ fuel ih=>
    have hq:=read_root hc
    simp only [pushReadCheck,Bool.and_eq_true] at hc
    unfold pushPlanAux at hs
    by_cases hz : s.cells[q]!.id=0
    · simp [hz] at hs
      subst ms
      simp
    · simp only [hz,beq_iff_eq,if_false] at hs
      by_cases hheart : (heart s.cells[q]!.id && p != some q)=true
      · have heq : (s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q)=false := by
          have hh : heart s.cells[q]!.id=true ∧ (p != some q)=true := by simpa only [Bool.and_eq_true] using hheart
          simp [hz,hh.1,show p≠some q from bne_iff_ne.mp hh.2]
        simp only [hheart,if_true] at hs
        simp only [heq,Bool.false_eq_true,if_false] at hc
        cases hstep : step g q d with
        | none=>simp [hstep,bind,Option.bind] at hs
        | some z=>
          rcases z with ⟨r,th⟩
          simp only [hstep,Bool.and_eq_true] at hc
          simp only [hstep,bind,Option.bind] at hs
          cases hp : pushPlanAux g s p fuel r th with
          | none=>simp [hp] at hs
          | some rest=>
            simp only [hp,Pure.pure,Option.some.injEq] at hs
            subst ms
            intro z hz
            rcases List.mem_cons.mp hz with hh|hh
            · subst z; exact ⟨hq,read_root hc.2.2⟩
            · exact ih hc.2.2 hp z hh
      · simp [hheart] at hs

theorem push_plan_support {R : Nat→Bool} {g : Geometry} {s : State} {p : Option Nat}
    {q d : Nat} {ms : List (Nat×Nat×Nat)}
    (hc : pushReadCheck R g s p (g.rows.size+1) q d=true)
    (hs : pushPlan g s q d p=some ms) :
    ∀ z∈ms,R z.1=true ∧ R z.2.1=true :=
  plan_support hc hs

end HyperbolicBugma.GuardedPush
