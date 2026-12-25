import PortChartData
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic

def firstGroups : List Nat := [0,1,2,3,4]
def middleGroups : List Nat := [5,7]
def lastGroups : List Nat := [8,10,11,12]
def singleGroups : List Nat := [6]

theorem first_group_data : firstGroups.all (fun i=>
    (groups[i]!.foldl min 32 /8==0) && groups[i]!.all (fun k=>decide (k<32 ∧ k/8≤1)))=true := by native_decide
theorem middle_group_data : middleGroups.all (fun i=>
    (groups[i]!.foldl min 32 /8==1) && (groups[i]!.foldl max 0 /8==2) &&
    groups[i]!.all (fun k=>decide (k<32 ∧ (k/8=1∨k/8=2))))=true := by native_decide
theorem last_group_data : lastGroups.all (fun i=>
    (decide (groups[i]!.foldl min 32 /8≥2)) && (groups[i]!.foldl max 0 /8==3) &&
    groups[i]!.all (fun k=>decide (k<32 ∧ (k/8=2∨k/8=3))))=true := by native_decide

theorem first_group_ready {i : Nat} (hi : i∈firstGroups) :
    groupAllowed .first groups[i]! ∧ ∀ x,windowQuery groups[i]! x=true→WindowKind.first.query x := by
  have h:=List.all_eq_true.mp first_group_data i hi
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  · intro x hx
    unfold windowQuery at hx
    rw [h.1,if_pos rfl] at hx
    change firstQuery x
    exact of_decide_eq_true hx

theorem middle_group_ready {i : Nat} (hi : i∈middleGroups) (j : Nat) :
    groupAllowed (.middle j) groups[i]! ∧ ∀ x,windowQuery groups[i]! x=true→(WindowKind.middle j).query x := by
  have h:=List.all_eq_true.mp middle_group_data i hi
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  · intro x hx
    unfold windowQuery at hx
    rw [h.1.1,h.1.2] at hx
    change middleQuery x
    exact of_decide_eq_true (by simpa only [show (1:Nat)≠0 by decide,show (2:Nat)≠3 by decide,if_false] using hx)

theorem last_group_ready {i : Nat} (hi : i∈lastGroups) :
    groupAllowed .last groups[i]! ∧ ∀ x,windowQuery groups[i]! x=true→WindowKind.last.query x := by
  have h:=List.all_eq_true.mp last_group_data i hi
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  constructor
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  · intro x hx
    unfold windowQuery at hx
    have he : groups[i]!.foldl min 32 /8≠0 := by omega
    rw [if_neg he,h.1.2,if_pos rfl] at hx
    change lastQuery x
    exact of_decide_eq_true hx

end HyperbolicBugma.GlobalTransport
