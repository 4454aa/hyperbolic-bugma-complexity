import BallSymmetry
import BaseAlgebra
namespace HyperbolicBugma.NearTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.Periodic HyperbolicBugma.RoomSweep HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.FullState

def allPorts : List Nat := [0,1,2,3]

def footprintBallChecked : Bool :=
  (ball3.map Frame.c0).contains origin.c0 &&
  allPorts.all (fun a=>
    (ball3.map Frame.c0).contains (nextFrame origin a).c0 &&
    allPorts.all (fun b=>
      (ball3.map Frame.c0).contains (nextFrame (nextFrame origin a) b).c0 &&
      allPorts.all (fun c=>
        (ball3.map Frame.c0).contains (nextFrame (nextFrame (nextFrame origin a) b) c).c0))) &&
  allPorts.all (fun p=>allPorts.all (fun h=>
    (events1.map fun e=>baseTransform (getRow [] 0 origin) p h e.center).all
      (fun x=>(ball3.map Frame.c0).contains x)))

theorem footprint_ball_verified : footprintBallChecked=true := by native_decide

theorem port_mem {a : Nat} (ha : a<4) : a∈allPorts := by simp [allPorts];omega

theorem center_ball : origin.c0∈ball3.map Frame.c0 := by
  have H:=footprint_ball_verified
  simp only [footprintBallChecked,Bool.and_eq_true] at H
  exact List.contains_iff_mem.mp H.1.1

theorem path_one_ball {a : Nat} (ha : a<4) :
    (nextFrame origin a).c0∈ball3.map Frame.c0 := by
  have H:=footprint_ball_verified
  simp only [footprintBallChecked,Bool.and_eq_true] at H
  have hA:=List.all_eq_true.mp H.1.2 a (port_mem ha)
  simp only [Bool.and_eq_true] at hA
  exact List.contains_iff_mem.mp hA.1

theorem path_two_ball {a b : Nat} (ha : a<4) (hb : b<4) :
    (nextFrame (nextFrame origin a) b).c0∈ball3.map Frame.c0 := by
  have H:=footprint_ball_verified
  simp only [footprintBallChecked,Bool.and_eq_true] at H
  have hA:=List.all_eq_true.mp H.1.2 a (port_mem ha)
  simp only [Bool.and_eq_true] at hA
  have hB:=List.all_eq_true.mp hA.2 b (port_mem hb)
  simp only [Bool.and_eq_true] at hB
  exact List.contains_iff_mem.mp hB.1

theorem path_three_ball {a b c : Nat} (ha : a<4) (hb : b<4) (hc : c<4) :
    (nextFrame (nextFrame (nextFrame origin a) b) c).c0∈ball3.map Frame.c0 := by
  have H:=footprint_ball_verified
  simp only [footprintBallChecked,Bool.and_eq_true] at H
  have hA:=List.all_eq_true.mp H.1.2 a (port_mem ha)
  simp only [Bool.and_eq_true] at hA
  have hB:=List.all_eq_true.mp hA.2 b (port_mem hb)
  simp only [Bool.and_eq_true] at hB
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hB.2 c (port_mem hc))

theorem contact_ball {p h : Nat} (hp : p<4) (hh : h<4) {e : CanonicalEvent} (he : e∈events1) :
    baseTransform (getRow [] 0 origin) p h e.center∈ball3.map Frame.c0 := by
  have H:=footprint_ball_verified
  simp only [footprintBallChecked,Bool.and_eq_true] at H
  have hP:=List.all_eq_true.mp H.2 p (port_mem hp)
  have hH:=List.all_eq_true.mp hP h (port_mem hh)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hH _ (List.mem_map.mpr ⟨e,he,rfl⟩))

end HyperbolicBugma.NearTransport
