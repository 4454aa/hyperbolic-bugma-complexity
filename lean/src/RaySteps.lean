import StraightFrames
import CanonicalFrame
import FullRules

/-! A genuine exact open-map ray cannot revisit an open cell. The actual
bounded rayAux therefore coincides with the unbounded "until wall" loop;
using N as fuel is justified for all valid positively oriented frames. -/
namespace HyperbolicBugma.RayPaths
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.StraightFrames HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.FullGeometry HyperbolicBugma.FullRules HyperbolicBugma.FullState

def goodFrames {n : Nat} (fs : Vector Frame n) : Prop :=
  ∀ i : Fin n, gramValid fs[i]=true ∧ det fs[i]=Phi.one

theorem find_center {n : Nat} (fs : Vector Frame n) (v : Vec) (q : Fin n)
    (h : findIndex fs v=some q) : fs[q].c0=v := by
  unfold findIndex at h
  have H := List.find?_some h
  exact of_decide_eq_true H

theorem neighbor_index (F : Frame) (d : Fin 4) :
    (neighborsOf F)[d.val]! = (nextFrame F d.val).c0 := by
  rcases port_cases d with H|H|H|H <;> subst d
  · change (neighborsOf F)[0]! = (nextFrame F 0).c0
    apply vec_ext <;> apply phi_ext <;> simp [neighborsOf,nextFrame,moveVec,rotate,rotateOnce,eastBoost,neg,unitK,shift,Vec.add,Vec.sub,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one] <;> omega
  · change (neighborsOf F)[1]! = (nextFrame F 1).c0
    apply vec_ext <;> apply phi_ext <;> simp [neighborsOf,nextFrame,moveVec,rotate,rotateOnce,eastBoost,neg,unitK,shift,Vec.add,Vec.sub,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one] <;> omega
  · change (neighborsOf F)[2]! = (nextFrame F 2).c0
    apply vec_ext <;> apply phi_ext <;> simp [neighborsOf,nextFrame,moveVec,rotate,rotateOnce,eastBoost,neg,unitK,shift,Vec.add,Vec.sub,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one] <;> omega
  · change (neighborsOf F)[3]! = (nextFrame F 3).c0
    apply vec_ext <;> apply phi_ext <;>
    simp [neighborsOf,nextFrame,moveVec,rotate,rotateOnce,eastBoost,neg,unitK,shift,
      Vec.add,Vec.sub,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one] <;> omega

theorem step_semantics {n : Nat} (fs : Vector Frame n) (p q : Fin n) (d h : Facing)
    (hs : stepOf fs p d=some (q,h)) :
    fs[q].c0=(nextFrame fs[p] d.val).c0 ∧
    ∃ b : Facing, h=opposite b ∧ (nextFrame fs[q] b.val).c0=fs[p].c0 := by
  unfold stepOf at hs
  cases hh : findIndex fs (nextFrame fs[p] d.val).c0 with
  | none => erw [hh] at hs; contradiction
  | some q' =>
    erw [hh] at hs
    change ((neighborsOf fs[q']).findIdx? (fun c=>c==fs[p].c0)).bind (fun b=>some (q',face (b+2)))=some (q,h) at hs
    cases hb : (neighborsOf fs[q']).findIdx? (fun c=>c==fs[p].c0) with
    | none => erw [hb] at hs; contradiction
    | some b =>
      erw [hb] at hs
      simp at hs
      obtain ⟨hq,hh'⟩ := hs
      subst q
      have hc := find_center fs _ q' hh
      obtain ⟨hbl,hmatch,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hb
      have hlen : (neighborsOf fs[q']).length=4 := by simp [neighborsOf]
      rw [hlen] at hbl
      let bd : Facing := ⟨b,hbl⟩
      have hm : (neighborsOf fs[q'])[bd.val]! = fs[p].c0 := by
        rw [getElem!_pos _ _ (by simpa [bd,hlen] using hbl)]
        exact of_decide_eq_true hmatch
      refine ⟨hc,bd,?_,?_⟩
      · simpa [opposite,bd,face] using hh'.symm
      · rwa [←neighbor_index] 

theorem step_straight_advance {n : Nat} (fs : Vector Frame n) (hf : goodFrames fs)
    (p q : Fin n) (d h : Facing) (hs : stepOf fs p d=some (q,h)) (k : Nat) :
    straightCenter fs[q] h k = straightCenter fs[p] d (k+1) := by
  obtain ⟨hc,b,hh,hb⟩ := step_semantics fs p q d h hs
  let F := nextFrame fs[p] d.val
  have hg : gramValid F=true := nextFrame_gram fs[p] d (hf p).1
  have hd : det F=Phi.one := nextFrame_det fs[p] d (hf p).2
  obtain ⟨j,hj⟩ := same_center_rotation F fs[q] hg (hf q).1 hc.symm hd (hf q).2
  have H0 : (nextFrame F (opposite d).val).c0=fs[p].c0 := next_back _ _
  have H1 : (nextFrame F (shiftPort b j).val).c0=fs[p].c0 := by
    rw [←neighboring_ports_rotate F j b,←hj]
    exact hb
  have he := neighbor_injective F hg (shiftPort b j) (opposite d) (H1.trans H0.symm)
  have hdir : shiftPort h j=d := by rw [hh,opposite_shift,he,opposite_twice]
  rw [hj,straight_rotate,hdir,straight_succ]


end HyperbolicBugma.RayPaths
