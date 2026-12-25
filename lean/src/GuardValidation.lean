import PeriodicMembership
import PortAddresses
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical

def firstOpen := lockPlaced[0]!++lockPlaced[1]!
def firstWall := lockForbidden[0]!++lockForbidden[1]!
def middleOpen := lockPlaced[2]!++lockPlaced[3]!
def middleWall := lockForbidden[2]!++lockForbidden[3]!
def lastOpen := (lockPlaced[6]!++lockPlaced[7]!).map (shift inverse)
def lastWall := (lockForbidden[6]!++lockForbidden[7]!).map (shift inverse)

def openA (x : Vec) : Bool := decide (nonpos (forward seam0.v x)) && A.contains x
def wallA (x : Vec) : Bool := decide (nonpos (forward seam0.v x)) && !(A.contains x)
def openM (x : Vec) : Bool := decide (middleZone x) && M.contains x
def wallM (x : Vec) : Bool := decide (middleZone x) && !(M.contains x)
def openZ (x : Vec) : Bool := decide (lastZone x) && Zbase.contains x
def wallZ (x : Vec) : Bool := decide (lastZone x) && !(Zbase.contains x)

set_option maxHeartbeats 0 in
theorem guards_checked : firstOpen.all openA=true ∧ firstWall.all wallA=true ∧
    middleOpen.all openM=true ∧ middleWall.all wallM=true ∧
    lastOpen.all openZ=true ∧ lastWall.all wallZ=true := by native_decide

theorem first_open {x : Vec} (h : x∈firstOpen) (n : Nat) : x∈periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.1 x h
  simp only [openA,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ha
  exact (first_zone ha.1).mpr ha.2

theorem first_wall {x : Vec} (h : x∈firstWall) (n : Nat) : x∉periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.2.1 x h
  simp only [wallA,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ha
  intro hx
  have ht := List.contains_iff_mem.mpr ((first_zone ha.1).mp hx)
  rw [ha.2] at ht
  contradiction

theorem middle_open {x : Vec} (h : x∈middleOpen) {n j : Nat} (hj : j≤n-3) :
    iterate frame j x∈periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.2.2.1 x h
  simp only [openM,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ha
  exact (middle_zone ha.1 hj).mpr ha.2

theorem middle_wall {x : Vec} (h : x∈middleWall) {n j : Nat} (hj : j≤n-3) :
    iterate frame j x∉periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.2.2.2.1 x h
  simp only [wallM,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ha
  intro hx
  have ht := List.contains_iff_mem.mpr ((middle_zone ha.1 hj).mp hx)
  rw [ha.2] at ht
  contradiction

theorem last_open {x : Vec} (h : x∈lastOpen) (n : Nat) :
    iterate frame (n-3) x∈periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.2.2.2.2.1 x h
  simp only [openZ,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ha
  exact (last_zone ha.1).mpr ha.2

theorem last_wall {x : Vec} (h : x∈lastWall) (n : Nat) :
    iterate frame (n-3) x∉periodicMap n := by
  have ha:=List.all_eq_true.mp guards_checked.2.2.2.2.2 x h
  simp only [wallZ,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ha
  intro hx
  have ht := List.contains_iff_mem.mpr ((last_zone ha.1).mp hx)
  rw [ha.2] at ht
  contradiction

end HyperbolicBugma.Periodic
