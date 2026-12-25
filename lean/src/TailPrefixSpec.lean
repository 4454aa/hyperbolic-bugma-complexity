import TailPrefixData
import FieldMetric

namespace HyperbolicBugma.TailPrefixSpec
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.PhiInequalities HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric HyperbolicBugma.SampleMargins
open HyperbolicBugma.TailPrefixData HyperbolicBugma.CutSampleData

theorem checkNear_spec {v : Vec} {x : RadialAngle} (h : checkNear v x=true) :
    Future v ∧ closeSq 2 (fieldSample (HyperbolicBugma.RationalDisk.cayley (disk x)) precision bracketQ) v := by
  unfold checkNear at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,hp⟩,hd⟩ := h
  refine ⟨center_future hn hp,?_⟩
  unfold closeSq Le
  rw [hn,pmul_one,TailSeparation.dot_swap]
  rw [TailSeparation.dot_swap v] at hd
  exact Or.inr hd

theorem lock_point_spec (i : Fin 4) {j : Nat} (hj : j<(lockPrefix i).length) :
    checkNear (lockPrefixCenter i j) (lockPrefix i)[j]! = true ∧
    (decide ((lockPrefix i)[j]!.radius<2^16) || (List.finRange 4).all fun k=>
      i==k || separated (lockPrefix i)[j]! (lockPrefix k).getLast!)=true := by
  have h:=lock_prefix_verified
  unfold lockCheckPrefix at h
  have hm : ∀ k : Fin 4,k∈List.finRange 4 := by decide
  have h' := List.all_eq_true.mp h i (hm i)
  have hh := List.all_eq_true.mp h' j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true] using hh

theorem cross_point_spec (i : Fin 4) {j : Nat} (hj : j<(crossPrefix i).length) :
    checkNear (crossPrefixCenter i j) (crossPrefix i)[j]! = true ∧
    (decide ((crossPrefix i)[j]!.radius<2^16) || (List.finRange 4).all fun k=>
      i==k || separated (crossPrefix i)[j]! (crossPrefix k).getLast!)=true := by
  have h:=cross_prefix_verified
  unfold crossCheckPrefix at h
  have hm : ∀ k : Fin 4,k∈List.finRange 4 := by decide
  have h' := List.all_eq_true.mp h i (hm i)
  have hh := List.all_eq_true.mp h' j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true] using hh

end HyperbolicBugma.TailPrefixSpec
