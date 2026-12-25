import FermiTemplateWindow

namespace HyperbolicBugma.FermiScaleMetric
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow

theorem scale_dot (c d : Phi) (u v : Vec) :
    dot (Vec.scale c u) (Vec.scale d v)=(c.mul d).mul (dot u v) := by
  rw [dot_scale_left,dot_scale_right,pmul_assoc]

theorem scale_future {c : Phi} (hc : c.positive=true) {u : Vec} (hu : Future u) :
    Future (Vec.scale c u) := by
  refine ⟨positive_mul hc hu.1,?_⟩
  rw [scale_dot]
  exact positive_mul (positive_mul hc hc) hu.2

theorem close_scale {c d : Phi} (hc : c.positive=true) (hd : d.positive=true)
    {u v : Vec} {K : Int} :
    closeSq K (Vec.scale c u) (Vec.scale d v)↔closeSq K u v := by
  unfold closeSq
  simp only [scale_dot,sq_mul]
  have he : (Z (K*K)).mul (((c.mul c).mul (dot u u)).mul ((d.mul d).mul (dot v v)))=
      ((sq c).mul (sq d)).mul ((Z (K*K)).mul ((dot u u).mul (dot v v))) := by
    unfold sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he]
  have hpos:=positive_mul (positive_mul hc hc) (positive_mul hd hd)
  constructor
  · exact fun h=>le_cancel_left h hpos
  · exact fun h=>le_mul_left h (Or.inr hpos)

theorem far_scale {c d : Phi} (hc : c.positive=true) (hd : d.positive=true)
    {u v : Vec} {K : Int} :
    farSq K (Vec.scale c u) (Vec.scale d v)↔farSq K u v := by
  unfold farSq
  simp only [scale_dot,sq_mul]
  have he : (Z (K*K)).mul (((c.mul c).mul (dot u u)).mul ((d.mul d).mul (dot v v)))=
      ((sq c).mul (sq d)).mul ((Z (K*K)).mul ((dot u u).mul (dot v v))) := by
    unfold sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he]
  have hpos:=positive_mul (positive_mul hc hc) (positive_mul hd hd)
  constructor
  · exact fun h=>lt_cancel_left h hpos
  · exact fun h=>lt_mul_left h hpos

theorem close_eq_norm_unsquare {u v : Vec} (hu : Future u) (hv : Future v)
    (hn : dot u u=dot v v) {K : Int} (hK : 0<K) (h : closeSq K u v) :
    Le (dot u v) ((Z K).mul (dot u u)) := by
  apply sq_le_pos_imp (future_product hu hv) (positive_mul (integer_pos K hK) hu.2)
  unfold closeSq at h
  rw [←hn] at h
  rw [sq_mul,z_sq]
  exact h

end HyperbolicBugma.FermiScaleMetric
