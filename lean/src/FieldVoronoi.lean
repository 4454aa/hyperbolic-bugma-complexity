import ExactVoronoi

namespace HyperbolicBugma.FieldVoronoi
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.DistanceCoefficient

theorem sides_sum_general (v : Vec) :
    ((sq (ExactVoronoi.T v)).sub (sq (phi.mul v.x))).add
      ((sq (ExactVoronoi.T v)).sub (sq (phi.mul v.y)))=
      (phi.mul (dot v v)).sub (C.mul (sq v.k)) := by
  have H : (sq (phi.mul v.x)).add (sq (phi.mul v.y))=
      phi.mul ((sq v.k).sub (dot v v)) := by
    rw [sq_mul,sq_mul,←pmul_add]
    unfold sq
    rw [pmul_assoc]
    change phi.mul (phi.mul ((sq v.x).add (sq v.y)))=phi.mul ((sq v.k).sub (dot v v))
    congr 1
    unfold dot
    apply phi_ext <;> simp [Phi.sub,sq] <;> omega
  have hT : sq (ExactVoronoi.T v)=(⟨2,-1⟩ : Phi).mul (sq v.k) := by
    unfold ExactVoronoi.T
    rw [sq_mul]
    rfl
  rw [hT]
  apply phi_ext
  · have hh:=congrArg Phi.a H
    simp [C,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_add,Int.mul_sub] at hh ⊢
    omega
  · have hh:=congrArg Phi.b H
    simp [C,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_add,Int.mul_sub] at hh ⊢
    omega

theorem side_bound_general (v : Vec)
    (hx1 : NN ((ExactVoronoi.T v).sub (phi.mul v.x))) (hx2 : NN ((ExactVoronoi.T v).add (phi.mul v.x)))
    (hy1 : NN ((ExactVoronoi.T v).sub (phi.mul v.y))) (hy2 : NN ((ExactVoronoi.T v).add (phi.mul v.y))) :
    NN ((phi.mul (dot v v)).sub (C.mul (sq v.k))) := by
  have hx:=nn_mul hx1 hx2
  have hy:=nn_mul hy1 hy2
  rw [square_difference] at hx hy
  have h:=nn_add hx hy
  rwa [sides_sum_general v] at h

/-- This works for a general homogeneous field-valued timelike sample,
    not only for norm-one integral tile centers. Four local closed
    bisector tests imply strict distance less than one neighbor distance,
    expressed after squaring out the positive normalization weight. -/
theorem generalized_voronoi_radius (v : Vec) (hp : v.k.positive=true)
    (hx1 : NN ((ExactVoronoi.T v).sub (phi.mul v.x))) (hx2 : NN ((ExactVoronoi.T v).add (phi.mul v.x)))
    (hy1 : NN ((ExactVoronoi.T v).sub (phi.mul v.y))) (hy2 : NN ((ExactVoronoi.T v).add (phi.mul v.y))) :
    (((sq phi).mul (dot v v)).sub (sq v.k)).positive=true := by
  have h:=side_bound_general v hx1 hx2 hy1 hy2
  have h' := nn_mul (Or.inr (by decide : phi.positive=true)) h
  rw [pmul_sub,←pmul_assoc,←pmul_assoc] at h'
  have hC : ((phi.mul C).sub Phi.one).positive=true := by decide
  have hk:=positive_mul hp hp
  have hplus:=positive_mul hC hk
  erw [psub_mul,pone_mul] at hplus
  have hsum:=positive_add_weak hplus h'
  have he : (((phi.mul C).mul (sq v.k)).sub (sq v.k)).add
    (((sq phi).mul (dot v v)).sub ((phi.mul C).mul (sq v.k)))=
    ((sq phi).mul (dot v v)).sub (sq v.k) := by
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  exact he ▸ hsum

end HyperbolicBugma.FieldVoronoi
