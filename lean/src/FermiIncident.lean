import FermiTemplateWindow

namespace HyperbolicBugma.FermiIncident
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiTemplateWindow

/-- Lorentz analogue of the squared distance to a coordinate geodesic:
    an arbitrary point's transverse component controls its distance
    from *every* point of the vertical axis. -/
theorem vertical_projection_gap (u v : Vec) (hv : v.x=Phi.zero) :
    (sq (dot u v)).sub ((dot u u).mul (dot v v)) =
      phi.mul (((sq u.x).mul (dot v v)).add (sq ((u.k.mul v.y).sub (u.y.mul v.k)))) := by
  unfold dot sq
  rw [hv]
  simp only [FermiStrip.pmul_zero,pmul_comm Phi.zero,FermiStrip.pmul_zero,FermiStrip.padd_zero,nn_zero_add]
  simp only [pmul_sub,psub_mul,pmul_add,padd_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem transverse_far {B : Int} {u v : Vec} (hu : Future u) (hv : Future v)
    (hvert : v.x=Phi.zero)
    (htrans : Lt ((Z (B*B)).mul (dot u u)) (phi.mul (sq u.x))) :
    farSq B u v := by
  have h1 := lt_mul_right htrans hv.2
  have h2 : Le ((phi.mul (sq u.x)).mul (dot v v)) (sq (dot u v)) := by
    have he := vertical_projection_gap u v hvert
    have hA := nn_mul (Or.inr (by decide : phi.positive=true))
      (nn_square ((u.k.mul v.y).sub (u.y.mul v.k)))
    have hB := nn_mul (Or.inr hu.2) (Or.inr hv.2)
    have hNN := nn_add hB hA
    have hh : (sq (dot u v)).sub ((phi.mul (sq u.x)).mul (dot v v))=
      ((dot u u).mul (dot v v)).add
        (phi.mul (sq ((u.k.mul v.y).sub (u.y.mul v.k)))) := by
      rw [pmul_add,←pmul_assoc] at he
      apply phi_ext
      · have h := congrArg Phi.a he
        simp only [Phi.sub,Phi.add] at h ⊢
        omega
      · have h := congrArg Phi.b he
        simp only [Phi.sub,Phi.add] at h ⊢
        omega
    unfold Le
    rw [hh]
    exact hNN
  unfold farSq
  rw [←pmul_assoc]
  exact lt_trans_le h1 h2

theorem line_spatial_gap (t : LinePoint) :
    phi.mul (sq t.s)=(t.c.sub t.d).mul (t.c.add t.d) := by
  have h:=t.norm
  have he : (t.c.sub t.d).mul (t.c.add t.d)=(sq t.c).sub (sq t.d) := by
    unfold sq
    simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm]
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rw [he,←h]
  apply phi_ext <;> simp [Phi.sub] <;> omega

theorem fermi_transverse_lower (t r : LinePoint) :
    Le ((Z 2).mul (t.d.mul ((sq r.c).mul (t.c.sub t.d))))
      (phi.mul (sq (fermi t r).x)) := by
  have h:=le_add_right (line_c_ge_d t) (c:=t.d)
  have he : t.d.add t.d=(Z 2).mul t.d := by
    apply phi_ext <;> simp [Z,Phi.add,Phi.mul] <;> omega
  rw [he] at h
  have h1:=le_mul_left h (line_c_ge_d t)
  have h2:=le_mul_right h1 (nn_square r.c)
  have h3 : ((t.c.sub t.d).mul (t.c.add t.d)).mul (sq r.c)=phi.mul (sq (fermi t r).x) := by
    rw [←line_spatial_gap]
    unfold fermi
    rw [sq_mul]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [h3] at h2
  simpa only [pmul_assoc,pmul_comm,pmul_left_comm] using h2

theorem anchor_dot_gap (t r : LinePoint) :
    (dot (fermi t r) (fermi axisOrigin r)).sub
      ((denom t r).mul r.d)=(sq r.c).mul (t.c.sub t.d) := by
  rw [fermi_dot]
  have h1 : lineDot t axisOrigin=t.c := by
    unfold lineDot axisOrigin
    simp only [pmul_one,FermiStrip.pmul_zero]
    apply phi_ext <;> simp [Phi.sub,Phi.zero]
  have h2 : lineDot r r=sq r.d := r.norm
  rw [h1,h2]
  unfold denom
  change (((t.d.mul Phi.one).mul (sq r.d)).add _).sub _=_
  rw [pmul_one]
  change (((t.d.mul (sq r.d)).add ((r.c.mul r.c).mul (t.c.sub (t.d.mul Phi.one))))).sub _=_
  rw [pmul_one]
  have h3 : (t.d.mul r.d).mul r.d=t.d.mul (sq r.d) := by rw [pmul_assoc]; rfl
  rw [h3,normSum_sub]
  rfl

theorem fermi_incident_far {B C : Int} (t r s : LinePoint)
    (hBC : B*B≤2*(C-1))
    (hgap : Lt ((Z C).mul ((denom t r).mul r.d)) (dot (fermi t r) (fermi axisOrigin r))) :
    farSq B (fermi t r) (fermi axisOrigin s) := by
  let D := denom t r
  let A := (sq r.c).mul (t.c.sub t.d)
  have hD : D.positive=true := positive_mul t.dpos r.dpos
  have h0 : Lt ((Z (C-1)).mul (D.mul r.d)) A := by
    unfold Lt at *
    have hh:=anchor_dot_gap t r
    change (dot (fermi t r) (fermi axisOrigin r)).sub (D.mul r.d)=A at hh
    have hEq : A.sub ((Z (C-1)).mul (D.mul r.d))=
        (dot (fermi t r) (fermi axisOrigin r)).sub ((Z C).mul (D.mul r.d)) := by
      rw [←hh,show Z C=(Z (C-1)).add Phi.one by
        apply phi_ext <;> simp [Z,Phi.add,Phi.one] <;> omega,padd_mul,pone_mul]
      apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
    rwa [hEq]
  have h1:=lt_mul_left h0 t.dpos
  have h2:=lt_mul_left h1 (integer_pos 2 (by decide))
  have hEq : (Z 2).mul (t.d.mul ((Z (C-1)).mul (D.mul r.d)))=
      (Z (2*(C-1))).mul (sq D) := by
    rw [show Z (2*(C-1))=(Z 2).mul (Z (C-1)) by rw [z_mul]]
    unfold D denom sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [hEq] at h2
  have h3 := lt_trans_le h2 (fermi_transverse_lower t r)
  have h4 := le_mul_right (le_z hBC) (nn_square D)
  have h5 := le_trans_lt h4 h3
  apply transverse_far (fermi_future t r) (fermi_future axisOrigin s)
  · unfold fermi axisOrigin
    dsimp only
    rw [pmul_comm Phi.zero,FermiStrip.pmul_zero]
  · rw [fermi_norm]
    exact h5

end HyperbolicBugma.FermiIncident
