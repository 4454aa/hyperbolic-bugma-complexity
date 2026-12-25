import FermiLocalCoordinates
import FermiIncident
import FermiShoulder

namespace HyperbolicBugma.FermiLocalShoulder
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiAdvance HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FermiIncident HyperbolicBugma.FermiShoulder
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FrameUniqueness

def localP (t : LinePoint) (j : Nat) := inverseShift (southFrame j) (fermi t (axis j))

theorem localP_norm (t : LinePoint) (j : Nat) : dot (localP t j) (localP t j)=AddressCoefficients.sq t.d := by
  unfold localP
  rw [inverse_preserves_dot _ (south_frame_gram j),fermi_norm]
  unfold denom
  rw [axis_d,pmul_one]

theorem localP_future (t : LinePoint) (j : Nat) : Future (localP t j) := by
  refine ⟨?_,?_⟩
  · change (dot (southFrame j).c0 (fermi t (axis j))).positive=true
    rw [south_center]
    exact future_product (anchor_actual 0 j).2 (fermi_future t (axis j))
  · rw [localP_norm]
    exact positive_mul t.dpos t.dpos

theorem localP_x (t : LinePoint) (j : Nat) (ht : t.s.positive=true) :
    (localP t j).x.positive=true := by
  unfold localP
  rw [horizontal_local]
  exact positive_mul ht (axis j).cpos

theorem localP_y (t : LinePoint) (j : Nat) : NN (pneg (localP t j).y) := by
  unfold localP
  rw [horizontal_local]
  change NN (pneg (((axis j).s.mul (axis j).c).mul (t.d.sub t.c)))
  have hs : NN (axis j).s := advanceN_s_nonneg j _ (Or.inl rfl)
  have h:=nn_mul (nn_mul hs (Or.inr (axis j).cpos)) (line_c_ge_d t)
  unfold pneg
  have he : Phi.zero.sub (((axis j).s.mul (axis j).c).mul (t.d.sub t.c))=
      ((axis j).s.mul (axis j).c).mul (t.c.sub t.d) := by
    rw [pmul_sub,pmul_sub]
    apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
  rwa [he]

theorem localP_transverse {C B : Int} (t : LinePoint) (j : Nat)
    (hBC : B*B≤2*(C-1))
    (hgap : Lt ((Z C).mul t.d) (localP t j).k) :
    Lt ((Z (B*B)).mul (dot (localP t j) (localP t j)))
      (phi.mul (AddressCoefficients.sq (localP t j).x)) := by
  have hP : (localP t j).k=t.d.add ((AddressCoefficients.sq (axis j).c).mul (t.c.sub t.d)) := by
    unfold localP
    rw [horizontal_local]
  rw [hP] at hgap
  have h0 : Lt ((Z (C-1)).mul t.d) ((AddressCoefficients.sq (axis j).c).mul (t.c.sub t.d)) := by
    unfold Lt at *
    have he : (((AddressCoefficients.sq (axis j).c).mul (t.c.sub t.d))).sub ((Z (C-1)).mul t.d)=
      (t.d.add ((AddressCoefficients.sq (axis j).c).mul (t.c.sub t.d))).sub ((Z C).mul t.d) := by
      rw [show Z C=(Z (C-1)).add Phi.one by
        apply phi_ext <;> simp [Z,Phi.add,Phi.one] <;> omega,padd_mul,pone_mul]
      apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
    rwa [he]
  have h1:=lt_mul_left h0 t.dpos
  have h2:=lt_mul_left h1 (integer_pos 2 (by decide))
  have he : (Z 2).mul (t.d.mul ((Z (C-1)).mul t.d))=
      (Z (2*(C-1))).mul (AddressCoefficients.sq t.d) := by
    rw [←z_mul]
    unfold AddressCoefficients.sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he] at h2
  have h3:=lt_trans_le h2 (fermi_transverse_lower t (axis j))
  have h4:=le_mul_right (le_z hBC) (nn_square t.d)
  rw [localP_norm]
  have hx : (localP t j).x=(fermi t (axis j)).x := by unfold localP; rw [horizontal_local]; rfl
  rw [hx]
  exact le_trans_lt h4 h3

/-- The shoulder in each translated vertex chart avoids the whole
    vertical geodesic; arbitrary elevated rows are allowed. -/
theorem local_shoulder_vertical_far (t : LinePoint) (j : Nat) {C B : Int}
    (ht : t.s.positive=true) (hBC : B*B≤2*(C-1))
    (hgap : Lt ((Z C).mul t.d) (localP t j).k)
    (v : Vec) (hv : Future v) (hvert : v.x=Phi.zero)
    (a b : Int) (ha : 0≤a) (hab : a≤b) (hb : 0<b)
    (hvy : NN (pneg (spin (localP t j) a b).y)) :
    farSq B (spin (localP t j) a b) v :=
  shoulder_vertical_far _ v (localP_future t j) hv a b ha hab hb
    (localP_x t j ht) (localP_y t j) hvy hvert (localP_transverse t j hBC hgap)

end HyperbolicBugma.FermiLocalShoulder
