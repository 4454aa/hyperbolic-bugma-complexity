import FermiAllColumns
import FermiMiddleClear
namespace HyperbolicBugma.FermiRadialMono
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.FermiLocalShoulder
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiHighRowShoulder HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FermiAnyChartAttach


theorem line_c_cross_mono {a b : LinePoint} (ha : NN a.s) (hb : NN b.s)
    (h : Le (a.s.mul b.d) (b.s.mul a.d)) : Le (a.c.mul b.d) (b.c.mul a.d) := by
  have h1:=le_sq h (nn_mul ha (Or.inr b.dpos)) (nn_mul hb (Or.inr a.dpos))
  have h2:=le_mul_left h1 (Or.inr (by decide : phi.positive=true))
  have h3:=le_add_left (c:=sq (a.d.mul b.d)) h2
  have hEq (t u : LinePoint) :
      (sq (t.d.mul u.d)).add (phi.mul (sq (t.s.mul u.d)))=sq (t.c.mul u.d) := by
    rw [sq_mul,sq_mul,sq_mul]
    rw [←pmul_assoc,←padd_mul,←t.norm]
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rw [hEq a b,pmul_comm a.d b.d,hEq b a] at h3
  exact sq_le_pos_imp (positive_mul a.cpos b.dpos) (positive_mul b.cpos a.dpos) h3

theorem local_time_cross_mono {a b : LinePoint} (j : Nat) (h : Le (a.c.mul b.d) (b.c.mul a.d)) :
    Le ((localP a j).k.mul b.d) ((localP b j).k.mul a.d) := by
  have h' : Le ((a.c.sub a.d).mul b.d) ((b.c.sub b.d).mul a.d) := by
    unfold Le at *
    rw [psub_mul,psub_mul,pmul_comm b.d a.d]
    have he : ((b.c.mul a.d).sub (a.d.mul b.d)).sub ((a.c.mul b.d).sub (a.d.mul b.d))=
        (b.c.mul a.d).sub (a.c.mul b.d) := by apply phi_ext <;> simp [Phi.sub] <;> omega
    rwa [he]
  have h2:=le_mul_left h' (nn_square (axis j).c)
  unfold localP
  rw [horizontal_local,horizontal_local]
  simp only [padd_mul,pmul_assoc]
  rw [←pmul_assoc,←pmul_assoc,pmul_comm b.d a.d]
  exact le_add_left (by simpa only [pmul_assoc] using h2)

theorem local_time_far {C : Int} (t : LinePoint) (j : Nat) (hC : 0<C)
    (h : Lt ((Z C).mul t.d) (localP t j).k) :
    farSq C (anchor 0 j) (fermi t (axis j)) := by
  have hK : (localP t j).k=dot (anchor 0 j) (fermi t (axis j)) := by
    unfold localP
    change dot (southFrame j).c0 (fermi t (axis j))=_
    rw [south_center]
  have hs:=lt_sq h (positive_mul (integer_pos C hC) t.dpos) (Or.inr (localP_future t j).1)
  unfold farSq
  rw [←hK,(anchor_actual 0 j).1,pone_mul,fermi_norm]
  unfold denom
  rw [axis_d,pmul_one,sq_mul,z_sq] at *
  exact hs

theorem radial_far_mono {C : Int} (j : Nat) (hC : 0<C) {a b : LinePoint}
    (ha : NN a.s) (hb : NN b.s) (hcross : Le (a.s.mul b.d) (b.s.mul a.d))
    (hfar : farSq C (anchor 0 j) (fermi a (axis j))) :
    farSq C (anchor 0 j) (fermi b (axis j)) := by
  have h:=local_far_k a j hC hfar
  have h1:=lt_mul_right h b.dpos
  have h2:=local_time_cross_mono j (line_c_cross_mono ha hb hcross)
  have h3:=lt_trans_le h1 h2
  rw [pmul_assoc,pmul_comm a.d b.d,←pmul_assoc] at h3
  exact local_time_far b j hC (lt_cancel_right h3 a.dpos)

end HyperbolicBugma.FermiRadialMono
