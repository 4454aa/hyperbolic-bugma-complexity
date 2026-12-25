import FieldNearestBounds
import AllCenters

namespace HyperbolicBugma.GeneralTimelike
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice HyperbolicBugma.FramePorts HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.AllCenters

theorem sample_coord_gap_x {v : Vec} (hv : (dot v v).positive=true) :
    ((sq v.k).sub (sq v.x)).positive=true := by
  have hEq : (sq v.k).sub (sq v.x)=
      (dot v v).add (((⟨-1,1⟩ : Phi).mul (sq v.x)).add (phi.mul (sq v.y))) := by
    apply phi_ext
    all_goals
      simp [dot,sq,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_add]
      omega
  rw [hEq]
  exact positive_add_weak hv
    (nn_add (nn_mul (Or.inr (by decide)) (nn_square _))
      (nn_mul (Or.inr (by decide)) (nn_square _)))

theorem sample_coord_gap_y {v : Vec} (hv : (dot v v).positive=true) :
    ((sq v.k).sub (sq v.y)).positive=true := by
  have hEq : (sq v.k).sub (sq v.y)=
      (dot v v).add (((⟨-1,1⟩ : Phi).mul (sq v.y)).add (phi.mul (sq v.x))) := by
    apply phi_ext
    all_goals
      simp [dot,sq,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_add]
      omega
  rw [hEq]
  exact positive_add_weak hv
    (nn_add (nn_mul (Or.inr (by decide)) (nn_square _))
      (nn_mul (Or.inr (by decide)) (nn_square _)))

theorem sample_neighbor_time_positive (v : Vec) (hv : (dot v v).positive=true) (hp : v.k.positive=true) (d : Fin 4) :
    (dot (nextFrame origin d.val).c0 v).positive=true := by
  have hx:=sample_coord_gap_x hv
  have hy:=sample_coord_gap_y hv
  have h0 : dot nearNorth v=phi.mul (v.k.add v.y) := by
    apply phi_ext <;> simp [nearNorth,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi] <;> omega
  have h1 : dot nearEast v=phi.mul (v.k.sub v.x) := by
    apply phi_ext <;> simp [nearEast,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one,phi] <;> omega
  have h2 : dot nearSouth v=phi.mul (v.k.sub v.y) := by
    apply phi_ext <;> simp [nearSouth,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one,phi] <;> omega
  have h3 : dot nearWest v=phi.mul (v.k.add v.x) := by
    apply phi_ext <;> simp [nearWest,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi] <;> omega
  have hc : ∀ e : Fin 4, e=0∨e=1∨e=2∨e=3 := by decide
  rcases hc d with rfl|rfl|rfl|rfl
  · change (dot (nextFrame origin 0).c0 v).positive=true
    rw [north_c,h0]
    exact positive_mul (by decide) (positive_sum_of_sq hp hy)
  · change (dot (nextFrame origin 1).c0 v).positive=true
    rw [east_c,h1]
    exact positive_mul (by decide) (positive_diff_of_sq hp hx)
  · change (dot (nextFrame origin 2).c0 v).positive=true
    rw [south_c,h2]
    exact positive_mul (by decide) (positive_diff_of_sq hp hy)
  · change (dot (nextFrame origin 3).c0 v).positive=true
    rw [west_c,h3]
    exact positive_mul (by decide) (positive_sum_of_sq hp hx)


theorem reduce_sample_pos (d : Fin 4) {v : Vec} (hv : (dot v v).positive=true) (hp : v.k.positive=true) :
    (reduce d v).k.positive=true := by rw [reduce_time]; exact sample_neighbor_time_positive v hv hp d

theorem shift_sample_pos (d : Fin 4) {v : Vec} (hv : (dot v v).positive=true) (hp : v.k.positive=true) :
    (shift (boost d) v).k.positive=true := by
  have he : shift (boost d) v=reduce (opposite d) v := by
    unfold reduce; rw [←invFrame_action,opposite_inverse,opposite_twice]
  rw [he]; exact reduce_sample_pos _ hv hp

end HyperbolicBugma.GeneralTimelike
