import AtlasLookup
import LocalWindows
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.RoomTransport

def movedFrame : Nat→Frame→Frame
  | 0,F=>F
  | k+1,F=>compose frame (movedFrame k F)

theorem moved_center (k : Nat) (F : Frame) : (movedFrame k F).c0=iterate frame k F.c0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [movedFrame,compose,iterate,ih]

theorem moved_gram (k : Nat) {F : Frame} (h : gramValid F=true) : gramValid (movedFrame k F)=true := by
  induction k with
  | zero => exact h
  | succ k ih => exact compose_gram frame_gram ih

theorem first_placed {F : Frame} (h : F∈AFrames) (n : Nat) : F∈periodicFrames n :=
  List.mem_append.mpr (Or.inl h)

theorem middle_placed_aux {F : Frame} (h : F∈MFrames) {k j : Nat} (hj : j≤k) :
    movedFrame j F∈tailFrames k := by
  induction j generalizing k with
  | zero => cases k <;> exact List.mem_append.mpr (Or.inl h)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨movedFrame j F,ih (by omega),rfl⟩)

theorem middle_placed {F : Frame} (h : F∈MFrames) {n j : Nat} (hj : j≤n-3) :
    movedFrame j F∈periodicFrames n := List.mem_append.mpr (Or.inr (middle_placed_aux h hj))

theorem last_placed_aux {F : Frame} (h : F∈ZFrames) (k : Nat) : movedFrame k F∈tailFrames k := by
  induction k with
  | zero => exact List.mem_append.mpr (Or.inr h)
  | succ k ih => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨movedFrame k F,ih,rfl⟩))

theorem last_placed {F : Frame} (h : F∈ZFrames) (n : Nat) : movedFrame (n-3) F∈periodicFrames n :=
  List.mem_append.mpr (Or.inr (last_placed_aux h _))

/-- The full ordered local frame, including both tangent columns, is placed
at its exact periodic address. An index from the efficient atlas lookup
identifies this very frame. -/
theorem middle_lookup {F : Frame} (h : F∈MFrames) {n j : Nat} (hj : j≤n-3) :
    ∃ i, (periodicAtlas n).index.get? (iterate frame j F.c0)=some i ∧
      (periodicAtlas n).frames[i]! = movedFrame j F := by
  rw [← moved_center]
  exact periodic_indexed_frame n (middle_placed h hj)

theorem last_lookup {F : Frame} (h : F∈ZFrames) (n : Nat) :
    ∃ i, (periodicAtlas n).index.get? (iterate frame (n-3) F.c0)=some i ∧
      (periodicAtlas n).frames[i]! = movedFrame (n-3) F := by
  rw [← moved_center]
  exact periodic_indexed_frame n (last_placed h n)

theorem first_lookup {F : Frame} (h : F∈AFrames) (n : Nat) :
    ∃ i, (periodicAtlas n).index.get? F.c0=some i ∧ (periodicAtlas n).frames[i]! = F :=
  periodic_indexed_frame n (first_placed h n)

end HyperbolicBugma.GlobalGeometry
