import GoalWorldWords
import TimerFrameSweep
import ActionHaloGraph
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalTransport HyperbolicBugma.GramInverse
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierProjection
open HyperbolicBugma.StraightFrames HyperbolicBugma.Segments
set_option maxHeartbeats 1000000
attribute [local irreducible] timerInitialGeometry periodicAtlas pFrames

theorem worldSafe_sound {F : Frame} {d : Fin 4} (h : actionWorldSafe F d.val=true) :
    ∀ x∈actionWorldPoints F d.val,nonpos (forward seam0.v x) ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]! := by
  intro x hx
  unfold actionWorldSafe at h
  simp only [Bool.and_eq_true] at h
  have H:=List.all_eq_true.mp h.2 x hx
  simp only [firstSafeWorld,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at H
  have hpark : x∉parkedCells := fun hm=>by rw [List.contains_iff_mem.mpr hm] at H;exact Bool.noConfusion H.1.2
  have hGoal : x∉goalCells := fun hm=>by rw [List.contains_iff_mem.mpr hm] at H;exact Bool.noConfusion H.2
  have h0 : goalCells[0]!∈goalCells := by native_decide
  have h1 : goalCells[1]!∈goalCells := by native_decide
  exact ⟨H.1.1,hpark,fun he=>hGoal (he.symm ▸ h0),fun he=>hGoal (he.symm ▸ h1)⟩

theorem worldOpen_sound {n : Nat} {F : Frame} {d : Fin 4} (hs : actionWorldSafe F d.val=true)
    (ho : actionWorldOpen F d.val=true) :
    ∀ x∈[F.c0,(nextFrame F 0).c0,(nextFrame F d.val).c0,(nextFrame (nextFrame F d.val) 0).c0],x∈periodicMap n := by
  intro x hx
  have hsafe:=worldSafe_sound hs x (by unfold actionWorldPoints; simp only [List.mem_append];apply Or.inl;simp at hx ⊢;rcases hx with h|h|h|h <;> simp [h])
  unfold actionWorldOpen at ho
  simp only [Bool.and_eq_true] at ho
  have H:=List.all_eq_true.mp ho.1 x hx
  exact (first_zone hsafe.1).mpr (List.contains_iff_mem.mp H)

theorem worldSide_sound {n : Nat} {F : Frame} {d : Fin 4} (hs : actionWorldSafe F d.val=true)
    (ho : actionWorldOpen F d.val=true) (hd : d.val%2=1) :
    ∀ x∈sideContacts F d.val,x∈periodicMap n ∧ (x=(nextFrame F 0).c0 ∨ x≠(nextFrame F d.val).c0) := by
  intro x hx
  have hsafe:=worldSafe_sound hs x (by unfold actionWorldPoints; simp [hd,hx])
  unfold actionWorldOpen at ho
  simp only [hd,if_true,Bool.and_eq_true] at ho
  have H:=List.all_eq_true.mp ho.2 x hx
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at H
  exact ⟨(first_zone hsafe.1).mpr (List.contains_iff_mem.mp H.1),H.2⟩

end HyperbolicBugma.GoalSpur
