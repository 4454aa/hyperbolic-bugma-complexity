import FermiShoulderMesh
import FermiAxisNearest

namespace HyperbolicBugma.FermiShoulderProjection
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiScaleMetric
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiShoulderMesh HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.CenterLattice HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.RoomTransport HyperbolicBugma.AllCenters HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.ActualRoomSeparation

theorem same_time_spatial_difference (u v : Vec) (hk : u.k=v.k)
    (hn : dot u u=dot v v) :
    phi.mul ((sq (u.x.sub v.x)).add (sq (u.y.sub v.y)))=
      (Z 2).mul ((dot u v).sub (dot u u)) := by
  have he : phi.mul ((sq (u.x.sub v.x)).add (sq (u.y.sub v.y)))=
      (((Z 2).mul (dot u v)).sub (dot u u)).sub (dot v v) := by
    unfold dot sq
    rw [hk]
    have htwo (x : Phi) : (Z 2).mul x=x.add x := by
      apply phi_ext <;> simp [Z,Phi.mul,Phi.add] <;> omega
    simp only [htwo,pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm]
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rw [he,←hn,pmul_sub]
  have htwo (x : Phi) : (Z 2).mul x=x.add x := by
    apply phi_ext <;> simp [Z,Phi.mul,Phi.add] <;> omega
  simp only [htwo]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem sign_cross_y_bound (u v : Vec) (hu : Future u) (hv : Future v)
    (hk : u.k=v.k) (hn : dot u u=dot v v)
    (hyu : NN (pneg u.y)) (hyv : NN v.y) (hc : closeSq 2 u v) :
    Le (phi.mul (sq v.y)) ((Z 2).mul (dot v v)) := by
  have h0 : Le v.y (v.y.sub u.y) := by
    unfold Le pneg at *
    have he : (v.y.sub u.y).sub v.y=Phi.zero.sub u.y := by
      apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rwa [he]
  have h1:=le_sq h0 hyv (le_nonneg hyv h0)
  have he : sq (v.y.sub u.y)=sq (u.y.sub v.y) := by
    have h : v.y.sub u.y=pneg (u.y.sub v.y) := by
      apply phi_ext <;> simp [Phi.sub,pneg,Phi.zero] <;> omega
    rw [h,square_neg]
  rw [he] at h1
  have h2 : Le (sq (u.y.sub v.y)) ((sq (u.x.sub v.x)).add (sq (u.y.sub v.y))) := by
    rw [padd_comm]
    unfold Le
    rw [normSum_sub]
    exact nn_square _
  have h3 := le_mul_left (le_trans h1 h2) (Or.inr (by decide : phi.positive=true))
  rw [same_time_spatial_difference u v hk hn] at h3
  have h4:=close_eq_norm_unsquare hu hv hn (by decide : (0:Int)<2) hc
  have h5 : Le ((dot u v).sub (dot u u)) (dot u u) := by
    unfold Le at *
    have he : (dot u u).sub ((dot u v).sub (dot u u))=
      ((Z 2).mul (dot u u)).sub (dot u v) := by
      apply phi_ext <;> simp [Z,Phi.sub,Phi.mul] <;> omega
    rwa [he]
  rw [←hn]
  exact le_trans h3 (le_mul_left h5 (integer_nn 2 (by decide)))

theorem spin_cross_y_bound (p : Vec) (hp : Future p) {b : Int} (hb : 0<b)
    (hB : Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y)))) ((Z (b*b)).mul (dot p p)))
    (a : Int) (hyu : NN (pneg (spin p a b).y)) (hyv : NN (spin p (a+1) b).y) :
    Le (phi.mul (sq (spin p (a+1) b).y)) ((Z 2).mul (dot (spin p (a+1) b) (spin p (a+1) b))) := by
  let u:=spin p a b
  let v:=spin p (a+1) b
  let A:=Z (d (a+1) b)
  let B:=Z (d a b)
  let U:=Vec.scale A u
  let V:=Vec.scale B v
  have hA : A.positive=true:=integer_pos _ (spin_den_pos _ _ hb)
  have hB' : B.positive=true:=integer_pos _ (spin_den_pos _ _ hb)
  have hu:=spin_future p hp a b hb
  have hv:=spin_future p hp (a+1) b hb
  have hU:=scale_future hA hu
  have hV:=scale_future hB' hv
  have hk : U.k=V.k := by
    unfold U V A B u v spin Vec.scale
    dsimp only
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  have hn : dot U U=dot V V := by
    unfold U V u v A B
    rw [scale_dot,scale_dot,spin_norm,spin_norm,←z_mul,←z_mul]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  have hyU : NN (pneg U.y) := by
    have h := nn_mul (Or.inr hA) hyu
    change NN (A.mul (pneg u.y)) at h
    change NN (pneg (A.mul u.y))
    have he : A.mul (pneg u.y)=pneg (A.mul u.y) := by
      unfold pneg
      rw [pmul_sub,FermiStrip.pmul_zero]
    rwa [←he]
  have hyV : NN V.y := nn_mul (Or.inr hB') hyv
  have hc := (close_scale hA hB').mpr (spin_consecutive_close p hp a b hb hB)
  have h:=sign_cross_y_bound U V hU hV hk hn hyU hyV hc
  unfold V v B at h
  rw [scale_dot] at h
  change Le (phi.mul (sq ((Z (d a b)).mul (spin p (a+1) b).y)))
    ((Z 2).mul (((Z (d a b)).mul (Z (d a b))).mul
      (dot (spin p (a+1) b) (spin p (a+1) b)))) at h
  rw [sq_mul] at h
  have he1 : phi.mul ((sq (Z (d a b))).mul (sq (spin p (a+1) b).y))=
      (sq (Z (d a b))).mul (phi.mul (sq (spin p (a+1) b).y)) := by
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he1] at h
  have he2 : (Z 2).mul (((Z (d a b)).mul (Z (d a b))).mul
      (dot (spin p (a+1) b) (spin p (a+1) b))) =
      (sq (Z (d a b))).mul ((Z 2).mul (dot (spin p (a+1) b) (spin p (a+1) b))) := by
    unfold sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he2] at h
  exact le_cancel_left h (positive_mul hB' hB')

def projectEast (u : Vec) : Vec := ⟨u.k,u.x,Phi.zero⟩

theorem project_norm (u : Vec) :
    dot (projectEast u) (projectEast u)=(dot u u).add (phi.mul (sq u.y)) := by
  unfold projectEast dot sq
  simp only [FermiStrip.pmul_zero,nn_add_zero,pmul_add]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem project_dot (u : Vec) : dot u (projectEast u)=dot (projectEast u) (projectEast u) := by
  unfold projectEast dot
  simp only [FermiStrip.pmul_zero,pmul_comm Phi.zero,FermiStrip.pmul_zero]

theorem project_future (u : Vec) (hu : Future u) : Future (projectEast u) := by
  refine ⟨hu.1,?_⟩
  rw [project_norm]
  exact positive_add_weak hu.2 (nn_mul (Or.inr (by decide)) (nn_square _))

theorem project_valid (u : Vec) (hn : NN ((dot u u).sub Phi.one)) :
    NN ((dot (projectEast u) (projectEast u)).sub Phi.one) := by
  rw [project_norm]
  have he : (((dot u u).add (phi.mul (sq u.y))).sub Phi.one)=
    ((dot u u).sub Phi.one).add (phi.mul (sq u.y)) := by
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rw [he]
  exact nn_add hn (nn_mul (Or.inr (by decide)) (nn_square _))

theorem project_close (u : Vec) (hu : Future u)
    (hy : Le (phi.mul (sq u.y)) ((Z 2).mul (dot u u))) :
    closeSq 2 u (projectEast u) := by
  have hv:=project_future u hu
  have h:=le_add_left (c:=dot u u) hy
  rw [←project_norm] at h
  have he : (dot u u).add ((Z 2).mul (dot u u))=(Z 3).mul (dot u u) := by
    have hh : (dot u u).add ((Z 2).mul (dot u u))=((Z 1).mul (dot u u)).add ((Z 2).mul (dot u u)) := by rw [show Z 1=Phi.one by rfl,pone_mul]
    rw [hh,←padd_mul,z_add]
    rfl
  rw [he] at h
  have h4:=le_trans h (le_mul_right (le_z (by decide : (3:Int)≤4)) (Or.inr hu.2))
  unfold closeSq
  rw [project_dot]
  have hh:=le_mul_right h4 (Or.inr hv.2)
  rw [pmul_assoc] at hh
  exact hh

theorem spin_x_nonneg (p : Vec) (a b : Int) (ha : 0≤a) (hab : a≤b)
    (hx : NN p.x) (hy : NN (pneg p.y)) : NN (spin p a b).x := by
  have hc : 0≤c a b := by unfold c; have :=Int.mul_self_le_mul_self ha hab; omega
  have hs : 0≤s a b := Int.mul_nonneg (Int.mul_nonneg (by decide) ha) (by omega)
  change NN (((Z (c a b)).mul p.x).sub ((Z (s a b)).mul p.y))
  have h1:=nn_mul (integer_nn _ hc) hx
  have h2:=nn_mul (integer_nn _ hs) hy
  have h:=nn_add h1 h2
  have he : ((Z (c a b)).mul p.x).add ((Z (s a b)).mul (pneg p.y))=
      ((Z (c a b)).mul p.x).sub ((Z (s a b)).mul p.y) := by
    unfold pneg
    rw [pmul_sub,FermiStrip.pmul_zero]
    apply phi_ext <;> simp [Phi.add,Phi.sub,Phi.zero] <;> omega
  rwa [he] at h

/-- At a crossing step of the shoulder mesh, the last sample is within
    closeSq2 of its projection to the east ray, which itself has a
    true forward-axis lattice center within closeSq2. -/
theorem shoulder_projection_attach (p : Vec) (hp : Future p)
    (hn : NN ((dot p p).sub Phi.one))
    {b : Int} (hb : 0<b)
    (hB : Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y)))) ((Z (b*b)).mul (dot p p)))
    (a : Nat) (ha : a+1≤b.toNat)
    (hx : NN p.x) (hy : NN (pneg p.y))
    (hPrev : NN (pneg (spin p a b).y)) (hEnd : NN (spin p (a+1:Nat) b).y) :
    ∃ n : Nat,closeSq 8 (spin p (a+1:Nat) b) (eastCenter n) := by
  let u:=spin p (a+1:Nat) b
  have hu:=spin_future p hp (a+1:Nat) b hb
  have hNorm:=(spin_sample_valid p hp hn (a+1:Nat) b hb).2
  have hh:=spin_cross_y_bound p hp hb hB (a:Int) hPrev hEnd
  have hproj:=project_close u hu hh
  let q:=projectEast u
  have hq:=project_future u hu
  have hqn:=project_valid u hNorm
  have hqx : NN q.x := spin_x_nonneg p (a+1:Nat) b (by omega)
    (by have h:=Int.toNat_of_nonneg (by omega : 0≤b); omega) hx hy
  obtain ⟨n,hn'⟩:=east_axis_nearest q hq hqn rfl hqx
  exact ⟨n,close_triangle hu hq (valid_center_future (east_frame_valid n)) hproj hn'⟩

end HyperbolicBugma.FermiShoulderProjection
