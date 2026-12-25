import LorentzCone
import SampleMargins
import ActualBalls

namespace HyperbolicBugma.FieldMetric
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport

/-- The exact homogeneous comparison is symmetric. -/
theorem close_symm {a b : Vec} {K : Int} (h : closeSq K a b) : closeSq K b a := by
  unfold closeSq at *
  rw [TailSeparation.dot_swap b a,pmul_comm (dot b b) (dot a a)]
  exact h

theorem close_mono {a b : Vec} {K L : Int} (ha : Future a) (hb : Future b)
    (hK : 0≤K) (hKL : K≤L) (h : closeSq K a b) : closeSq L a b := by
  unfold closeSq at *
  exact le_trans h (le_mul_right (le_z (Int.mul_self_le_mul_self hK hKL)) (nn_mul (Or.inr ha.2) (Or.inr hb.2)))

/-- The intrinsic triangle comparison loses only a fixed factor of 2.
    It is entirely within the original quadratic ring and does not
    postulate a continuum metric or a lattice covering theorem. -/
theorem close_triangle {a b c : Vec} {K L : Int}
    (ha : Future a) (hb : Future b) (hc : Future c)
    (hK : closeSq K a b) (hL : closeSq L b c) :
    closeSq (2*K*L) a c := by
  let A := dot a a
  let B := dot b b
  let C := dot c c
  let x := dot a b
  let y := dot b c
  let z := dot a c
  have hTriangle : Lt (B.mul z) ((Z 2).mul (x.mul y)) := triangle_product ha hb hc
  have hLeft := positive_mul hb.2 (future_product ha hc)
  have hRight := positive_mul (by decide : (Z 2).positive=true)
      (positive_mul (future_product ha hb) (future_product hb hc))
  have hSq := lt_le (lt_sq hTriangle hLeft (Or.inr hRight))
  rw [sq_mul,sq_mul,sq_mul,z_sq] at hSq
  change Le ((sq B).mul (sq z)) ((Z 4).mul ((sq x).mul (sq y))) at hSq
  have hx : closeSq K a b := hK
  have hy : closeSq L b c := hL
  unfold closeSq at hx hy
  have hxy := le_mul hx hy (nn_square y)
    (le_nonneg (nn_square x) hx)
  have hxy' := le_mul_left hxy (integer_nn 4 (by decide))
  change Le ((Z 4).mul ((sq x).mul (sq y))) ((Z 4).mul (((Z (K*K)).mul (A.mul B)).mul ((Z (L*L)).mul (B.mul C)))) at hxy'
  have he : (Z 4).mul (((Z (K*K)).mul (A.mul B)).mul ((Z (L*L)).mul (B.mul C))) =
      (sq B).mul ((Z ((2*K*L)*(2*K*L))).mul (A.mul C)) := by
    unfold sq
    have hZ : Z ((2*K*L)*(2*K*L))=(Z 4).mul ((Z (K*K)).mul (Z (L*L))) := by
      rw [z_mul,z_mul,show (2*K*L)*(2*K*L)=4*((K*K)*(L*L)) by rw [show (4:Int)=2*2 by decide]; ac_rfl]
    rw [hZ]
    simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he] at hxy'
  exact le_cancel_left (le_trans hSq hxy') (positive_mul hb.2 hb.2)

theorem not_close_far {a b : Vec} {K : Int} (hfar : farSq K a b) (hclose : closeSq K a b) : False := by
  unfold farSq Lt closeSq Le at *
  have hn := nn_not_negative hclose
  rw [neg_sub_swap] at hn
  rw [hfar] at hn
  contradiction

theorem center_future {a : Vec} (hn : dot a a=Phi.one) (hp : a.k.positive=true) : Future a := by
  refine ⟨hp,?_⟩; rw [hn]; decide

theorem close_center_le {a b : Vec} {K : Int} (ha : Future a) (hb : Future b)
    (hna : dot a a=Phi.one) (hnb : dot b b=Phi.one)
    (hpos : 0<K) (h : closeSq K a b) : Le (dot a b) (Z K) := by
  unfold closeSq at h
  rw [hna,hnb,pmul_one,pmul_one,←z_sq] at h
  rcases positive_trichotomy ((Z K).sub (dot a b)) with he|hp|hn
  · exact Or.inl he
  · exact Or.inr hp
  · exfalso
    rw [neg_sub_swap] at hn
    have hs := lt_sq hn (integer_pos K hpos) (Or.inr (future_product ha hb))
    unfold Lt at hs
    have hf:=nn_not_negative h
    rw [neg_sub_swap] at hf
    simp_all

theorem center_le_close {a b : Vec} {K : Int} (ha : Future a) (hb : Future b)
    (hna : dot a a=Phi.one) (hnb : dot b b=Phi.one) (hpos : 0≤K)
    (h : Le (dot a b) (Z K)) : closeSq K a b := by
  unfold closeSq
  rw [hna,hnb,pmul_one,pmul_one,←z_sq]
  exact le_sq h (Or.inr (future_product ha hb)) (integer_nn _ hpos)

theorem close_actual_nearest {p : Vec} (hp : p.k.positive=true)
    (hn : NN ((dot p p).sub Phi.one)) :
    ∃ v∈candidates (cutoff p), Future v ∧ closeSq 2 p v := by
  obtain ⟨v,hv,_,hclose⟩ := actual_nearest_center p hp hn
  obtain ⟨hvn,hvp,_⟩ := candidate_spec.mp hv
  refine ⟨v,hv,center_future hvn hvp,?_⟩
  unfold closeSq
  rw [hvn,pmul_one]
  have h1 : Le (sq (dot p v)) ((sq phi).mul (dot p p)) := Or.inr hclose
  have h2 : Le (sq phi) (Z (2*2)) := Or.inr (by decide)
  exact le_trans h1 (le_mul_right h2 (Or.inr (sample_nn_positive p hn)))

theorem sample_future {p : Vec} (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one)) :
    Future p := ⟨hp,sample_nn_positive _ hn⟩

theorem close_ball_member {target : List (Fin 4)} {a : Vec} {M : Nat} (h : a∈ballAt target M) :
    Future a ∧ closeSq M a (follow origin target).c0 := by
  obtain ⟨ha,hap,hM⟩:=ballAt_spec.mp h
  obtain ⟨ht,htp⟩:=word_sheet target
  have hLe : Le (dot (follow origin target).c0 a) (Z M) := nn_sub_from_not_greater hM
  rw [TailSeparation.dot_swap] at hLe
  exact ⟨center_future ha hap,center_le_close (center_future ha hap) (center_future ht htp) ha ht (by omega) hLe⟩

end HyperbolicBugma.FieldMetric
