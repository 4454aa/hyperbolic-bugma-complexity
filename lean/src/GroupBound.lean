import FullRules
import ContactBound

/-! Scratch-list size bounds for simultaneous pushes. They apply with the
same arbitrary geometry parameter as the complete rule engine. -/
namespace HyperbolicBugma.GroupBound
open HyperbolicBugma.FullRules HyperbolicBugma.FullState

structure PlanAcc (n : Nat) where
  failed : Bool
  planned : List (Push n)
  touched : List (Fin n)
  moved : List (Fin n)

def planEntry {n : Nat} (g : Geometry n) (s : State n) (protectedCell : Fin n)
    (ev : Event n) (a : PlanAcc n) : ForInStep (PlanAcc n) := Id.run do
  if ev.cell==some protectedCell then return .yield a
  let some q := ev.cell | return .done {a with failed:=true}
  let id := idAt s q
  if id==0 then return .yield a
  if !heart id then return .done {a with failed:=true}
  let some port := ev.port | return .done {a with failed:=true}
  let some ps := pushPlan g s q port (some protectedCell) | return .done {a with failed:=true}
  let cs := ps.flatMap (fun (q,r,_)=>[q,r])
  if cs.any (fun q=>a.touched.contains q) then return .done {a with failed:=true}
  return .yield ⟨false,a.planned++ps.reverse,a.touched++cs,a.moved++ps.map Prod.fst⟩

def planLoop {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) :
    List (Event n) → PlanAcc n → PlanAcc n
  | [],a => a
  | e::es,a =>
    match planEntry g s p e a with
    | .yield b => planLoop g s p es b
    | .done b => b

theorem planLoop_eq {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (es : List (Event n)) (a : PlanAcc n) :
    forIn (m:=Id) es a (planEntry g s p)=planLoop g s p es a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.forIn_cons,planLoop]
    cases he : planEntry g s p e a with
    | done b => rfl
    | yield b => exact ih b

def plannedGroup {n : Nat} (g : Geometry n) (s : State n) (es : List (Event n)) (p : Fin n) :
    Option (State n × List (Fin n)) := Id.run do
  let a := planLoop g s p es ⟨false,[],[],[]⟩
  if a.failed then return none
  let mut t := s
  for (q,r,h) in a.planned do t:=clear (writeId t r (idAt t q) h) q
  return some (t,a.moved)

theorem flatCells_length {n : Nat} (ps : List (Push n)) :
    (ps.flatMap (fun (q,r,_)=>[q,r])).length=2*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨q,r,h⟩ := p
    simp [ih]
    omega

def accBound {n : Nat} (a b : PlanAcc n) (k : Nat) : Prop :=
  b.planned.length≤a.planned.length+k*(n+1) ∧
  b.touched.length≤a.touched.length+2*k*(n+1) ∧
  b.moved.length≤a.moved.length+k*(n+1)

theorem accBound_refl {n : Nat} (a : PlanAcc n) (k : Nat) : accBound a a k := by
  unfold accBound; omega

theorem accBound_trans {n : Nat} {a b c : PlanAcc n} {k j : Nat}
    (h : accBound a b k) (h' : accBound b c j) : accBound a c (k+j) := by
  unfold accBound at *
  simp only [Nat.add_mul,Nat.mul_add] at *
  omega

def resulting {n : Nat} : ForInStep (PlanAcc n) → PlanAcc n
  | .yield b => b | .done b => b

theorem planEntry_bound {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (e : Event n) (a : PlanAcc n) :
    accBound a (resulting (planEntry g s p e a)) 1 := by
  unfold planEntry
  simp only [Id.run,bind,Pure.pure]
  split
  · exact accBound_refl _ _
  · cases he : e.cell with
    | none => simp [he,resulting,accBound]
    | some q =>
      simp only [he]
      split
      · exact accBound_refl _ _
      · split
        · simp [resulting,accBound]
        · cases hp : e.port with
          | none => simp [hp,resulting,accBound]
          | some port =>
            simp only [hp]
            cases hps : pushPlan g s q port (some p) with
            | none => simp [hps,resulting,accBound]
            | some ps =>
              simp only [hps]
              split
              · simp [resulting,accBound]
              · have H := pushPlanAux_length g s (some p) (n+1) q port ps hps
                simp only [resulting,accBound,List.length_append,List.length_reverse,List.length_map,flatCells_length,Nat.one_mul]
                omega

theorem planLoop_bound {n : Nat} (g : Geometry n) (s : State n) (p : Fin n)
    (es : List (Event n)) (a : PlanAcc n) : accBound a (planLoop g s p es a) es.length := by
  induction es generalizing a with
  | nil => exact accBound_refl _ _
  | cons e es ih =>
    have H := planEntry_bound g s p e a
    unfold planLoop
    cases he : planEntry g s p e a with
    | done b =>
      have hb : accBound a b 1 := by simpa [he,resulting] using H
      have hlen : 1≤(e::es).length := by simp
      change accBound a b (e::es).length
      unfold accBound at hb ⊢
      have h1 := Nat.mul_le_mul_right (n+1) hlen
      have h2 := Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 2 hlen)
      omega
    | yield b =>
      have hb : accBound a b 1 := by simpa [he,resulting] using H
      have hh := accBound_trans hb (ih b)
      simpa [Nat.add_comm] using hh

theorem plannedGroup_moved_bound {n : Nat} (g : Geometry n) (s : State n)
    (es : List (Event n)) (p : Fin n) {t : State n} {ms : List (Fin n)}
    (h : plannedGroup g s es p=some (t,ms)) :
    ms.length≤es.length*(n+1) := by
  let a := planLoop g s p es ⟨false,[],[],[]⟩
  have H := planLoop_bound g s p es ⟨false,[],[],[]⟩
  change accBound ⟨false,[],[],[]⟩ a es.length at H
  unfold plannedGroup at h
  change (if a.failed then none else _) = some (t,ms) at h
  split at h
  · contradiction
  · have he : a.moved=ms := by
      injection h with he
      exact congrArg Prod.snd he
    have Hb := H.2.2
    simp [he] at Hb
    exact Hb

end HyperbolicBugma.GroupBound
