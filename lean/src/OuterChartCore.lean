import ChartMove
import WireCertificateDirect
import GramInverse
import BaseAlgebra
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse HyperbolicBugma.BaseAlgebra
set_option maxHeartbeats 1000000
theorem chart_compose_right (A : ChartMove) (F H : Frame) :
    A.frm (compose F H)=compose (A.frm F) H := by
  apply frame_ext
  · change (A.frm (compose F H)).c0=shift (A.frm F) H.c0
    rw [A.center,A.shift_eq] <;> rfl
  · change (A.frm (compose F H)).c1=shift (A.frm F) H.c1
    have h := A.shift_eq (compose F H) unitX
    have h1 : shift (A.frm (compose F H)) unitX=(A.frm (compose F H)).c1 := by
      exact congrArg Frame.c1 (compose_unit_right (A.frm (compose F H)))
    have h2 : shift (compose F H) unitX=(compose F H).c1 := by
      exact congrArg Frame.c1 (compose_unit_right (compose F H))
    rw [h1,h2] at h
    rw [h,A.shift_eq] <;> rfl
  · change (A.frm (compose F H)).c2=shift (A.frm F) H.c2
    have h := A.shift_eq (compose F H) unitY
    have h1 : shift (A.frm (compose F H)) unitY=(A.frm (compose F H)).c2 := by
      exact congrArg Frame.c2 (compose_unit_right (A.frm (compose F H)))
    have h2 : shift (compose F H) unitY=(compose F H).c2 := by
      exact congrArg Frame.c2 (compose_unit_right (compose F H))
    rw [h1,h2] at h
    rw [h,A.shift_eq] <;> rfl

theorem chart_nextFrame (A : ChartMove) (F : Frame) (d : Nat) :
    A.frm (nextFrame F d)=nextFrame (A.frm F) d := by
  have hF : nextFrame F d=compose F (nextFrame origin d) := by
    rw [←nextFrame_shift,show origin=unitFrame by rfl,compose_unit_right]
  have hA : nextFrame (A.frm F) d=compose (A.frm F) (nextFrame origin d) := by
    rw [←nextFrame_shift,show origin=unitFrame by rfl,compose_unit_right]
  rw [hF,hA,chart_compose_right]

theorem chart_word_contacts (A : ChartMove) (F : Frame) (d : Nat) :
    (events1.map (fun e=>baseTransform (getRow [] 0 (A.frm F)) d 0 e.center)) =
      (events1.map (fun e=>baseTransform (getRow [] 0 F) d 0 e.center)).map A.pt := by
  rw [List.map_map]
  apply List.map_congr_left
  intro E hE
  unfold baseTransform
  rw [frameOf_row_exact,frameOf_row_exact,A.shift_eq] <;> rfl

theorem chart_wordPoints (A : ChartMove) (F : Frame) (d : Nat) :
    wordPoints (A.frm F) d=(wordPoints F d).map A.pt := by
  unfold wordPoints
  dsimp only
  simp only [←chart_nextFrame,A.center,List.map_append,List.map_cons,List.map_nil]
  by_cases hd : d%2=1
  · simp [hd,chart_word_contacts]
  · simp [hd]

end HyperbolicBugma.GlobalTransport
