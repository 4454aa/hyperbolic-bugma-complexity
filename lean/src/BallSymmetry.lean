import FrameUniqueness
import BaseAlgebra
namespace HyperbolicBugma.NearTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.RoomSweep

def reciprocalBallChecked : Bool :=
  ball3.all fun H=>
    gramValid H && (det H==Phi.one) &&
    ([0,1,2,3] : List (Fin 4)).all fun j=>
      (ball3.map Frame.c0).contains (inverseShift (compose H (rotationFrame j)) unitK)

theorem reciprocal_ball_verified : reciprocalBallChecked=true := by native_decide

theorem ball_gram {H : Frame} (h : H∈ball3) :
    gramValid H=true ∧ det H=Phi.one := by
  have hc:=List.all_eq_true.mp reciprocal_ball_verified H h
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  exact hc.1

theorem ball_reciprocal {H : Frame} (h : H∈ball3) (j : Fin 4) :
    inverseShift (compose H (rotationFrame j)) unitK∈ball3.map Frame.c0 := by
  have hc:=List.all_eq_true.mp reciprocal_ball_verified H h
  have hj : j∈([0,1,2,3] : List (Fin 4)) := by
    have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  simp only [Bool.and_eq_true] at hc
  have hx:=List.all_eq_true.mp hc.2 j hj
  exact List.contains_iff_mem.mp hx

theorem rotation_good (j : Fin 4) :
    gramValid (rotationFrame j)=true ∧ det (rotationFrame j)=Phi.one := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

/-- The radius-three neighborhood is intrinsically symmetric; the proof
uses one finite identity at the origin, not a finite search over maps. -/
theorem reciprocal_neighborhood {F D H : Frame} (hF : gramValid F=true)
    (hFD : det F=Phi.one) (hD : gramValid D=true) (hDD : det D=Phi.one)
    (hH : H∈ball3) (he : shift F H.c0=D.c0) :
    ∃ K∈ball3,shift D K.c0=F.c0 := by
  have hHG:=ball_gram hH
  have hG : gramValid (compose F H)=true :=
    HyperbolicBugma.BaseAlgebra.compose_gram F H hF hHG.1
  have hdG : det (compose F H)=Phi.one := by rw [det_mul,hFD,hHG.2];decide
  obtain ⟨j,hj⟩:=same_center_rotation (compose F H) D hG hD he hdG hDD
  obtain ⟨K,hK,hKv⟩:=List.mem_map.mp (ball_reciprocal hH j)
  refine ⟨K,hK,?_⟩
  have hq:=HyperbolicBugma.BaseAlgebra.compose_gram H (rotationFrame j) hHG.1 (rotation_good j).1
  rw [hj,compose_assoc,←shift_compose,hKv,inverseShift_right _ _ hq]
  exact congrArg Frame.c0 (compose_unit_right F)

end HyperbolicBugma.NearTransport
