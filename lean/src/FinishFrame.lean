import DamageFrame
import Init.Data.Range.Lemmas

namespace HyperbolicBugma.FinishFrame
open HyperbolicBugma.Game

def settleStep (g : Geometry) (q : Nat) (r : MProd Nat State) : ForInStep (MProd Nat State) :=
  if enemy r.2.cells[q]!.id then
    if (scan g r.2 q).isEmpty then .yield ⟨r.1,clear r.2 q⟩
    else .yield ⟨r.1+1,r.2⟩
  else .yield ⟨r.1,r.2⟩

def allSupported (g : Geometry) (s : State) (xs : List Nat) : Prop :=
  ∀ q∈xs, enemy s.cells[q]!.id=true → (scan g s q).isEmpty=false

theorem loop_supported (g : Geometry) (s : State) (xs : List Nat)
    (h : allSupported g s xs) (live : Nat) :
    forIn (m:=Id) xs (⟨live,s⟩ : MProd Nat State) (settleStep g) =
      (⟨live+(xs.filter (fun q => enemy s.cells[q]!.id)).length,s⟩ : MProd Nat State) := by
  induction xs generalizing live with
  | nil => simp
  | cons q xs ih =>
    have ht : allSupported g s xs := by
      intro a ha he
      exact h a (by simp [ha]) he
    rw [List.forIn_cons]
    by_cases he : enemy s.cells[q]!.id=true
    · have hs := h q (by simp) he
      simp [settleStep,he,hs,bind,ih ht]
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have he' : enemy s.cells[q]!.id=false := by
        cases hh : enemy s.cells[q]!.id <;> simp_all
      simpa [settleStep,he',bind] using ih ht live

def allIndices (s : State) : List Nat := List.range' 0 s.cells.size

/-- In the restricted reduction maps the protected enemy is always alive.
    Under the explicit support hypothesis, the global settlement reads all
    enemy locations but makes no change there. -/
theorem finish_supported (g : Geometry) (s : State)
    (hs : allSupported g s (allIndices s)) :
    finish g s =
      if s.cells[s.player]!.id != 1 then {s with status:=2}
      else if (scan g s s.player).isEmpty then {clear s s.player with status:=2}
      else if ((allIndices s).filter (fun q => enemy s.cells[q]!.id)).length==0 then {s with status:=1}
      else s := by
  unfold finish
  simp only [Std.Range.forIn_eq_forIn_range',Id.run,bind,Pure.pure, Std.Range.size, Nat.add_zero, Nat.sub_zero, Nat.div_one, Nat.add_sub_cancel]
  have hl := loop_supported g s (allIndices s) hs 0
  unfold allIndices at hl
  simp only [settleStep, Nat.zero_add] at hl
  unfold settleStep at hl
  rw [hl]
  rfl
theorem live_sentinel (g : Geometry) (s : State)
    (hs : allSupported g s (allIndices s))
    {q : Nat} (hq : q∈allIndices s) (he : enemy s.cells[q]!.id=true)
    (hp : s.cells[s.player]!.id=1) (hscan : (scan g s s.player).isEmpty=false) :
    finish g s=s := by
  have hmem : q ∈ ((allIndices s).filter (fun q => enemy s.cells[q]!.id)) := List.mem_filter.mpr ⟨hq,he⟩
  have hlen : ((allIndices s).filter (fun q => enemy s.cells[q]!.id)).length≠0 := by
    intro hh
    have hnil := List.length_eq_zero_iff.mp hh
    rw [hnil] at hmem
    simp at hmem
  simp [finish_supported g s hs,hp,hscan,hlen]

end HyperbolicBugma.FinishFrame
