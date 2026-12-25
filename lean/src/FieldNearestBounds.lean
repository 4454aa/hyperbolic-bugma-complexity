import FieldVoronoi
import CenterLattice

namespace HyperbolicBugma.FieldNearestBounds
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.FieldVoronoi HyperbolicBugma.CenterLattice

theorem spatial_norm (p : Vec) : (sq p.k).sub (dot p p)=phi.mul ((sq p.x).add (sq p.y)) := by
  apply phi_ext <;> simp [dot,sq,Phi.sub] <;> omega

theorem spatial_dot (p v : Vec) : (p.k.mul v.k).sub (dot p v)=phi.mul ((p.x.mul v.x).add (p.y.mul v.y)) := by
  apply phi_ext <;> simp [dot,Phi.sub] <;> omega

theorem cauchy_gap (p v : Vec) (hv : dot v v=Phi.one) :
    NN ((((sq p.k).sub (dot p p)).mul ((sq v.k).sub Phi.one)).sub
      (sq ((p.k.mul v.k).sub (dot p v)))) := by
  rw [spatial_norm,←gram_center v hv,spatial_dot,sq_mul]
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

theorem residual_identity (p n k d : Phi) :
    (((sq p).sub n).mul ((sq k).sub Phi.one)).sub (sq ((p.mul k).sub d)) =
      ((((p.mul p).add (p.mul p)).mul k).sub (sq k)).sub
        ((((p.mul k).add (p.mul k)).mul (p.sub d)).add
          ((((n.sub Phi.one).mul (sq k)).add (sq d)).add ((sq p).sub n))) := by
  unfold sq
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pone_mul,pmul_one,
    pmul_assoc,pmul_left_comm,pmul_comm]
  apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega

/-- Any exact tile center closer to a homogeneous field-valued point than
    the origin has time coordinate ≤2 p.k², provided the homogeneous norm
    is at least one. In particular enumeration can be polynomial in sample
    coefficient magnitude (no unbounded/geometric word search). -/
theorem nearer_bound (p v : Vec) (hv : dot v v=Phi.one) (hk : v.k.positive=true)
    (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one))
    (hd : NN (p.k.sub (dot p v))) :
    ((v.k.sub ((sq p.k).add (sq p.k))).positive=false) := by
  by_cases hbig : (v.k.sub ((sq p.k).add (sq p.k))).positive=true
  · exfalso
    have hc:=cauchy_gap p v hv
    rw [residual_identity] at hc
    have hpk := positive_mul hp hk
    have hd' := nn_mul (Or.inr (positive_add hpk hpk)) hd
    have hn' := nn_mul hn (nn_square v.k)
    have hn'' := nn_add hn' (nn_square (dot p v))
    have hsp : NN ((sq p.k).sub (dot p p)) := by
      rw [spatial_norm]
      exact nn_mul (Or.inr (by decide)) (nn_add (nn_square _) (nn_square _))
    have ht := nn_add hd' (nn_add hn'' hsp)
    let A := (sq v.k).sub (((sq p.k).add (sq p.k)).mul v.k)
    let B := ((((p.k.mul v.k).add (p.k.mul v.k)).mul (p.k.sub (dot p v))).add
        (((((dot p p).sub Phi.one).mul (sq v.k)).add (sq (dot p v))).add ((sq p.k).sub (dot p p))))
    have hA : A.positive=true := by
      unfold A
      have hh:=positive_mul hbig hk
      rwa [psub_mul] at hh
    have hB : NN B := ht
    have hsum:=positive_add_weak hA hB
    have ht' := nn_not_negative hc
    have he : pneg (((((p.k.mul p.k).add (p.k.mul p.k)).mul v.k).sub (sq v.k)).sub B)=A.add B := by
      unfold A
      apply phi_ext <;> simp [pneg,sq,Phi.zero,Phi.add,Phi.sub] <;> omega
    change (pneg (((((p.k.mul p.k).add (p.k.mul p.k)).mul v.k).sub (sq v.k)).sub B)).positive=false at ht'
    rw [he] at ht'
    rw [hsum] at ht'
    contradiction
  · cases he:(v.k.sub ((sq p.k).add (sq p.k))).positive
    · rfl
    · exact False.elim (hbig he)

end HyperbolicBugma.FieldNearestBounds
