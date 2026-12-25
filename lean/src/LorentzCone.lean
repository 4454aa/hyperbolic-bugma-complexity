import ActualNearest

namespace HyperbolicBugma.LorentzCone
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice
open HyperbolicBugma.FieldNearestBounds HyperbolicBugma.FieldMin

def Future (v : Vec) : Prop := v.k.positive=true ∧ (dot v v).positive=true

theorem cauchy_general (p v : Vec) :
    NN ((((sq p.k).sub (dot p p)).mul ((sq v.k).sub (dot v v))).sub
      (sq ((p.k.mul v.k).sub (dot p v)))) := by
  rw [spatial_norm p,spatial_norm v,spatial_dot,sq_mul]
  simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  have he : ((phi.mul ((sq p.x).add (sq p.y))).mul
       (phi.mul ((sq v.x).add (sq v.y))))=
      (sq phi).mul (((sq p.x).add (sq p.y)).mul ((sq v.x).add (sq v.y))) := by
    unfold sq; simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  -- Rearrange the common factor without introducing a square root.
  have hEq : ((phi.mul ((sq p.x).add (sq p.y))).mul
       (phi.mul ((sq v.x).add (sq v.y)))).sub
      ((sq phi).mul (sq ((p.x.mul v.x).add (p.y.mul v.y))))=
      (sq phi).mul (sq ((p.x.mul v.y).sub (p.y.mul v.x))) := by
    rw [he,normSum_mul,pmul_add]
    apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
  have hh := nn_mul (nn_square phi) (nn_square ((p.x.mul v.y).sub (p.y.mul v.x)))
  rw [←hEq] at hh
  simpa only [pmul_assoc,pmul_left_comm,pmul_comm] using hh


theorem spatial_nn (p : Vec) : NN ((sq p.k).sub (dot p p)) := by
  rw [spatial_norm]
  exact nn_mul (Or.inr (by decide)) (nn_add (nn_square _) (nn_square _))

theorem future_product {p q : Vec} (hp : Future p) (hq : Future q) :
    (dot p q).positive=true := by
  let A := (sq p.k).sub (dot p p)
  let B := (sq q.k).sub (dot q q)
  let S := (p.k.mul q.k).sub (dot p q)
  have hgap := cauchy_general p q
  change NN ((A.mul B).sub (sq S)) at hgap
  have hA : NN A := spatial_nn p
  have hN := positive_mul hp.2 (positive_mul hq.1 hq.1)
  have hM := nn_mul hA (Or.inr hq.2)
  have h := positive_add_weak hN (nn_add hM hgap)
  have he : ((dot p p).mul (sq q.k)).add ((A.mul (dot q q)).add ((A.mul B).sub (sq S))) =
      (sq (p.k.mul q.k)).sub (sq S) := by
    unfold A B sq
    simp only [pmul_sub,psub_mul,pmul_add,padd_mul,pmul_assoc,pmul_left_comm,pmul_comm]
    apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega
  change (((dot p p).mul (sq q.k)).add ((A.mul (dot q q)).add ((A.mul B).sub (sq S)))).positive=true at h
  rw [he] at h
  have hh := positive_diff_of_sq (positive_mul hp.1 hq.1) h
  have he' : (p.k.mul q.k).sub S=dot p q := by
    unfold S; apply phi_ext <;> simp [Phi.sub] <;> omega
  rwa [he'] at hh

theorem dot_sub_left (a b c : Vec) : dot (Vec.sub a b) c=(dot a c).sub (dot b c) := by
  unfold dot Vec.sub
  simp only [psub_mul,pmul_sub,padd_mul,pmul_add]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem dot_sub_right (a b c : Vec) : dot a (Vec.sub b c)=(dot a b).sub (dot a c) := by
  rw [TailSeparation.dot_swap a (Vec.sub b c),dot_sub_left,TailSeparation.dot_swap b a,TailSeparation.dot_swap c a]

def reflect (b c : Vec) : Vec :=
  Vec.sub (Vec.scale ((⟨2,0⟩ : Phi).mul (dot b c)) b) (Vec.scale (dot b b) c)

theorem reflect_dot (a b c : Vec) : dot a (reflect b c)=
    ((⟨2,0⟩ : Phi).mul ((dot a b).mul (dot b c))).sub ((dot b b).mul (dot a c)) := by
  unfold reflect
  rw [dot_sub_right,dot_scale_right,dot_scale_right]
  simp only [pmul_assoc,pmul_comm,pmul_left_comm]

theorem reflect_norm (b c : Vec) : dot (reflect b c) (reflect b c)=
    (sq (dot b b)).mul (dot c c) := by
  unfold reflect sq
  simp only [dot_sub_left,dot_sub_right,dot_scale_left,dot_scale_right]
  rw [TailSeparation.dot_swap c b]
  have htwo (x : Phi) : (⟨2,0⟩ : Phi).mul x=x.add x := by
    apply phi_ext <;> simp [Phi.mul,Phi.add] <;> omega
  simp only [htwo,padd_mul,pmul_add,psub_mul,pmul_sub,pmul_assoc,pmul_left_comm,pmul_comm]
  apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega

theorem dot_unitK (a : Vec) : dot a HyperbolicBugma.RoomTransport.unitK=a.k := by
  exact HyperbolicBugma.ActualNearest.dot_unit_right a

theorem unitK_future : Future HyperbolicBugma.RoomTransport.unitK := by unfold Future; decide

theorem reflect_unit_future {b : Vec} (hb : Future b) : Future (reflect b HyperbolicBugma.RoomTransport.unitK) := by
  constructor
  · have hsp := spatial_nn b
    have hsq := positive_mul hb.1 hb.1
    have hh := positive_add_weak hsq hsp
    have he : (reflect b HyperbolicBugma.RoomTransport.unitK).k=(sq b.k).add ((sq b.k).sub (dot b b)) := by
      unfold reflect
      rw [dot_unitK]
      change (((⟨2,0⟩ : Phi).mul b.k).mul b.k).sub ((dot b b).mul Phi.one)=_
      have ht : (⟨2,0⟩ : Phi).mul b.k=b.k.add b.k := by
        apply phi_ext <;> simp [Phi.mul,Phi.add] <;> omega
      rw [ht,padd_mul,pmul_one]
      apply phi_ext <;> simp [sq,Phi.add,Phi.sub] <;> omega
    change ((sq b.k).add ((sq b.k).sub (dot b b))).positive=true at hh
    rwa [he]
  · rw [reflect_norm]
    have h := positive_mul hb.2 hb.2
    exact positive_mul h unitK_future.2

theorem reflect_future {b c : Vec} (hb : Future b) (hc : Future c) : Future (reflect b c) := by
  constructor
  · have h := future_product (reflect_unit_future hb) hc
    have he : dot (reflect b HyperbolicBugma.RoomTransport.unitK) c=(reflect b c).k := by
      rw [TailSeparation.dot_swap,reflect_dot, dot_unitK b,dot_unitK c]
      unfold reflect
      rw [TailSeparation.dot_swap c b]
      apply phi_ext <;> simp [Vec.sub,Vec.scale,HyperbolicBugma.RoomTransport.unitK,Phi.mul,Phi.sub,Phi.one,Phi.zero,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
    rwa [he] at h
  · rw [reflect_norm]
    exact positive_mul (positive_mul hb.2 hb.2) hc.2

/-- A uniform, division-free Lorentz triangle bound.  For normalized
    vectors, cosh(ac) < 2 cosh(ab)cosh(bc).  Consequently no real metric
    or assumed triangle-law interface is needed for coarse tube routing. -/
theorem triangle_product {a b c : Vec} (ha : Future a) (hb : Future b) (hc : Future c) :
    (((⟨2,0⟩ : Phi).mul ((dot a b).mul (dot b c))).sub ((dot b b).mul (dot a c))).positive=true := by
  have h:=future_product ha (reflect_future hb hc)
  rwa [reflect_dot] at h

end HyperbolicBugma.LorentzCone
