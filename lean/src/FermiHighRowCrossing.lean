import FermiHorizontalAttachSplit
import FermiAxisNearest
import FermiRadialCrossing
namespace HyperbolicBugma.FermiHighRowCrossing
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiTemplateWindow
open HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiExactEndpoint HyperbolicBugma.FermiEdges
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPoint
open HyperbolicBugma.FermiHorizontalPointValid HyperbolicBugma.FermiVerticalRoute HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTemplateSize HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiScaleMetric HyperbolicBugma.FermiRadialCrossing

theorem scale_one (v : Vec) : Vec.scale Phi.one v=v := by
  apply vec_ext <;> exact pone_mul _

theorem anchor_horizontal_dot (j : Nat) : dot (anchor 0 j) (anchor 1 j)=
    Phi.one.add ((sq (axis j).c).mul (phi.sub Phi.one)) := by
  unfold anchor
  rw [fermi_dot,axis_d,axis_d,show lineDot (axis 0) (axis 1)=phi from line_axis_dot 0]
  have hn : lineDot (axis j) (axis j)=sq (axis j).d := (axis j).norm
  rw [hn,axis_d,show sq Phi.one=Phi.one by decide,pmul_one,pone_mul]
  rfl

theorem high_row_endpoint {C : Int} (hC : 1≤C) {k j : Nat}
    (hk : 2*C<(2:Int)^k) (hj : 2*k≤j) :
    farSq C (anchor 0 j) (anchor 1 j) := by
  have hc:=advance_lower_long hj axisOrigin (Or.inl rfl)
  change Le ((Z (2^k)).mul Phi.one) (axis j).c at hc
  rw [pmul_one] at hc
  have h2 := lt_trans_le (lt_z hk) hc
  have hs := lt_sq h2 (integer_pos _ (by omega : 0<2*C)) (Or.inr (axis j).cpos)
  have hhalf : Le Phi.one ((Z 2).mul (phi.sub Phi.one)) := Or.inr (by decide)
  have hq := le_mul_right hhalf (nn_square (axis j).c)
  rw [pone_mul,pmul_assoc,pmul_comm (phi.sub Phi.one)] at hq
  have hsq := lt_trans_le hs hq
  have hCC : 2*C≤(2*C)*(2*C) := by
    have hh := Int.mul_le_mul_of_nonneg_left (show 1≤2*C by omega) (show 0≤2*C by omega)
    rw [Int.mul_one] at hh
    exact hh
  have hsq' : Lt (Z (2*C)) ((Z 2).mul ((sq (axis j).c).mul (phi.sub Phi.one))) := by
    apply le_trans_lt _ hsq
    rw [z_sq]
    exact le_z hCC
  rw [show Z (2*C)=(Z 2).mul (Z C) by rw [z_mul]] at hsq'
  have hlt := lt_cancel_left hsq' (integer_pos 2 (by decide))
  have hgt : Lt (Z C) (dot (anchor 0 j) (anchor 1 j)) := by
    rw [anchor_horizontal_dot]
    have hplus : Le ((sq (axis j).c).mul (phi.sub Phi.one))
        (Phi.one.add ((sq (axis j).c).mul (phi.sub Phi.one))) := by
      rw [padd_comm]
      unfold Le
      rw [normSum_sub]
      exact Or.inr (by decide)
    exact lt_trans_le hlt hplus
  obtain ⟨hn,hF⟩:=anchor_actual 0 j
  obtain ⟨hn',hF'⟩:=anchor_actual 1 j
  unfold farSq
  rw [hn,hn',pmul_one,pmul_one,←z_sq]
  exact lt_sq hgt (integer_pos _ (by omega)) (Or.inr (future_product hF hF'))

/-- Every row beyond a fixed offset has a first mesh exit within its
    first horizontal step. This uses no continuum search. -/
theorem high_row_crossing {C : Int} (hC : 1≤C) {k j : Nat}
    (hk : 2*C<(2:Int)^k) (hj : 2*k≤j) :
    ∃ m,0<m ∧ m≤subdivisions j ∧
      farSq C (anchor 0 j) (point j m) ∧
      closeSq (6*C) (anchor 0 j) (point j m) ∧
      (∀ n,n<m→closeSq C (anchor 0 j) (point j n)) := by
  have hF:=(anchor_actual 0 j).2
  have hN:=high_row_endpoint hC hk hj
  have hstart : closeSq C (anchor 0 j) (point j 0) := by
    rw [horizontal_start_scale]
    let A := Z ((subdivisions j:Int)*(subdivisions j:Int))
    have hpos : A.positive=true := integer_pos _ (Int.mul_pos (by have h:=subdivisions_pos j; omega) (by have h:=subdivisions_pos j; omega))
    have hOne : Phi.one.positive=true:=by decide
    have hh : closeSq C (anchor 0 j) (anchor 0 j) := by
      unfold closeSq
      rw [(anchor_actual 0 j).1,show sq Phi.one=Phi.one by decide,pmul_one,pmul_one]
      change Le (Z 1) (Z (C*C))
      have h:=Int.mul_self_le_mul_self (by decide : (0:Int)≤1) hC
      exact le_z (by simpa using h)
    have hs := (close_scale hOne hpos).mpr hh
    simpa only [scale_one] using hs
  have hend : farSq C (anchor 0 j) (point j (subdivisions j)) := by
    rw [horizontal_end_scale]
    let D := (boostSample (subdivisions j) (subdivisions j) (by have h:=subdivisions_pos j; omega) (by omega) (by omega)).d
    have hpos : D.positive=true := (boostSample _ _ _ _ _).dpos
    have hs := (far_scale (by decide : Phi.one.positive=true) hpos).mpr hN
    simpa only [scale_one] using hs
  have hpoint : ∀ n,n≤subdivisions j→Future (point j n) := by
    intro n _
    have h:=point_valid j n
    exact sample_future h.1 h.2
  obtain ⟨m,hm0,hmN,hfar,hclose,hprefix⟩:=radial_crossing (anchor 0 j) hF (point j)
    (subdivisions j) hstart hend hpoint (fun n hn=>point_close j n (by omega))
  rw [show 2*C*3=6*C by omega] at hclose
  exact ⟨m,hm0,hmN,hfar,hclose,hprefix⟩

end HyperbolicBugma.FermiHighRowCrossing
