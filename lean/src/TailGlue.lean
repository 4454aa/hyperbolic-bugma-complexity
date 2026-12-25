import TailData
import TailFrame
import CrossingTransport
import LongLockCore

namespace HyperbolicBugma.TailGlue
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.TailData HyperbolicBugma.TailFrame HyperbolicBugma.TailSeparation

def actualLock : List (List Frame) := HyperbolicBugma.LongLock.tails
def actualCross : List (List Frame) := HyperbolicBugma.CrossingTransport.tails
def centers (fs : List Frame) : List Vec := fs.map Frame.c0

def sameSet (a b : List Vec) : Bool :=
  a.all (fun v => b.any (fun w => decide (w=v))) &&
  b.all (fun v => a.any (fun w => decide (w=v)))

def framesMatch (g : Gadget) (actual : List (List Frame)) : Bool :=
  decide (actual.length=g.tails.length) &&
    (List.range actual.length).all (fun i =>
      decide (centers actual[i]! = g.tails[i]!) &&
      [0,16,23].all (fun j => decide (pairOfFrame actual[i]![j]! = coeff g.tails[i]! j)))

theorem lock_frames_match : framesMatch lockGadget actualLock=true := by native_decide
theorem cross_frames_match : framesMatch crossGadget actualCross=true := by native_decide
theorem lock_core_match : sameSet (centers HyperbolicBugma.LongLock.core) lockGadget.core=true := by native_decide
theorem cross_core_match : sameSet (centers HyperbolicBugma.CrossingTransport.crossingCore.1) crossGadget.core=true := by native_decide

theorem pair_match {g : Gadget} {actual : List (List Frame)} (h : framesMatch g actual=true)
    {i j : Nat} (hi : i<actual.length) (hj : j∈([0,16,23]:List Nat)) :
    pairOfFrame actual[i]![j]! = coeff g.tails[i]! j := by
  simp only [framesMatch,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hh
  have h' := List.all_eq_true.mp hh.2 j hj
  simpa using h'

theorem wall_from_actual {g : Gadget} {actual : List (List Frame)}
    (hf : framesMatch g actual=true) (hc : check g=true) {i : Nat} (hi : i<actual.length)
    {z : Vec} (hz : z∈g.walls) (n : Nat) :
    ((dot (walkAxis n actual[i]![23]!).c0 z).sub Phi.one).positive=true := by
  have hlen : actual.length=g.tails.length := by
    simp only [framesMatch,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact hf.1
  have hix : i<g.tails.length := by omega
  have hm : g.tails[i]! ∈ g.tails := by
    rw [getElem!_pos g.tails i hix]
    exact List.getElem_mem _
  have h := walls_preserved hc hm hz n
  rw [center_walkAxis,pair_match hf hi (by simp)]
  exact h



theorem actual_index {g : Gadget} {actual : List (List Frame)}
    (hf : framesMatch g actual=true) {i : Nat} (hi : i<actual.length) :
    g.tails[i]! ∈ g.tails := by
  have hlen : actual.length=g.tails.length := by
    simp only [framesMatch,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact hf.1
  have hix : i<g.tails.length := by omega
  rw [getElem!_pos g.tails i hix]
  exact List.getElem_mem _

theorem core_from_actual {g : Gadget} {actual : List (List Frame)}
    (hf : framesMatch g actual=true) (hc : check g=true) {i : Nat} (hi : i<actual.length)
    {z : Vec} (hz : z∈g.core) (n : Nat) :
    ((dot (walkAxis n actual[i]![16]!).c0 z).sub margin).positive=true := by
  have hm := actual_index hf hi
  have h := core_separated hc hm hz n
  rw [center_walkAxis,pair_match hf hi (by simp)]
  exact h

theorem tails_from_actual {g : Gadget} {actual : List (List Frame)}
    (hf : framesMatch g actual=true) (hc : check g=true) {i j : Nat}
    (hi : i<actual.length) (hj : j<actual.length)
    (hij : g.tails[i]! ≠ g.tails[j]!) (n m : Nat) :
    ((dot (walkAxis n actual[i]![16]!).c0 (walkAxis m actual[j]![0]!).c0).sub margin).positive=true := by
  have h := tails_separated hc (actual_index hf hi) (actual_index hf hj) hij n m
  rw [center_walkAxis,center_walkAxis,pair_match hf hi (by simp),pair_match hf hj (by simp)]
  exact h

theorem lock_protected_wall {i : Nat} (hi : i<actualLock.length)
    {z : Vec} (hz : z∈lockGadget.walls) (n : Nat) :
    ((dot (walkAxis n actualLock[i]![23]!).c0 z).sub Phi.one).positive=true :=
  wall_from_actual lock_frames_match lock_verified hi hz n

theorem cross_protected_wall {i : Nat} (hi : i<actualCross.length)
    {z : Vec} (hz : z∈crossGadget.walls) (n : Nat) :
    ((dot (walkAxis n actualCross[i]![23]!).c0 z).sub Phi.one).positive=true :=
  wall_from_actual cross_frames_match TailData.crossing_verified hi hz n



def wallNorms (g : Gadget) : Bool :=
  g.walls.all (fun z => decide (dot z z=Phi.one))

theorem lock_wall_norms : wallNorms lockGadget=true := by native_decide
theorem cross_wall_norms : wallNorms crossGadget=true := by native_decide

/-- An extended physical tail cannot open any cell in the recorded protected
    wall set, at any distance on the ray. -/
theorem actual_wall_ne {g : Gadget} {actual : List (List Frame)}
    (hf : framesMatch g actual=true) (hc : check g=true) (hn : wallNorms g=true)
    {i : Nat} (hi : i<actual.length) {z : Vec} (hz : z∈g.walls) (n : Nat) :
    (walkAxis n actual[i]![23]!).c0 ≠ z := by
  have h := wall_from_actual hf hc hi hz n
  have hn' : dot z z=Phi.one := of_decide_eq_true (List.all_eq_true.mp hn z hz)
  intro he
  rw [he,hn'] at h
  contradiction

end HyperbolicBugma.TailGlue
