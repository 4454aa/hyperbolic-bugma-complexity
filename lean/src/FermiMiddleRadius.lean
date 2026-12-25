import FermiRadialMono
namespace HyperbolicBugma.FermiMiddleRadius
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



open HyperbolicBugma.FermiRadialMono

theorem radial_far_of_c_cross {C : Int} (j : Nat) (hC : 0<C) {a b : LinePoint}
    (hcross : Le (a.c.mul b.d) (b.c.mul a.d))
    (hfar : farSq C (anchor 0 j) (fermi a (axis j))) :
    farSq C (anchor 0 j) (fermi b (axis j)) := by
  have h:=local_far_k a j hC hfar
  have h1:=lt_mul_right h b.dpos
  have h2:=local_time_cross_mono j hcross
  have h3:=lt_trans_le h1 h2
  rw [pmul_assoc,pmul_comm a.d b.d,←pmul_assoc] at h3
  exact local_time_far b j hC (lt_cancel_right h3 a.dpos)

theorem right_far_back (j : Nat) (t : LinePoint) {C : Int}
    (hf : farSq C (anchor 0 j) (fermi (retreat t) (axis j))) :
    farSq C (anchor 1 j) (fermi t (axis j)) := by
  have he : xTranslate 1 (fermi (retreat t) (axis j))=fermi t (axis j) := by
    change eastBoost (fermi (retreat t) (axis j))=_
    rw [←fermi_advance_x,advance_retreat]
  rw [anchor_translate 1 j,←he]
  unfold farSq
  rwa [translate_dot,translate_dot,translate_dot]

theorem middle_samples_radius {C : Int} (j lo hi : Nat) (hlo : 0<lo) (hord : lo≤hi) (hhi : hi<subdivisions j)
    (hC : 1≤C) (hFarL : farSq C (anchor 0 j) (point j lo))
    (hFarR : farSq C (anchor 1 j) (point j hi))
    {p : Vec} (hp : p∈samples j lo (hi-lo)) :
    farSq C (anchor 0 j) p ∧ farSq C (anchor 1 j) p := by
  obtain ⟨m,hm0,hm1,hmEq⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (hi-lo) lo hp
  have hmHi : m≤hi := by omega
  let tL:=boostSample (subdivisions j) lo (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  let tR:=boostSample (subdivisions j) hi (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  let tM:=boostSample (subdivisions j) m (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have heL : point j lo=fermi tL (axis j) := point_direct j lo (by omega)
  have heR : point j hi=fermi tR (axis j) := point_direct j hi (by omega)
  have heM : p=fermi tM (axis j) := by rw [hmEq]; exact point_direct j m (by omega)
  have hFL : farSq C (anchor 0 j) (fermi tL (axis j)) := by rwa [←heL]
  have hFR : farSq C (anchor 0 j) (fermi (retreat tR) (axis j)) := right_far_transfer j tR (by rwa [←heR])
  have hn : (0:Int)<subdivisions j := by have h:=subdivisions_pos j; omega
  rw [heM]
  constructor
  · exact radial_far_mono j (by omega) (boostSample_s_nonneg hn (by omega) (by omega))
      (boostSample_s_nonneg hn (by omega) (by omega)) (left_sample_cross_mono hn (by omega) (by omega) (by omega)) hFL
  · apply right_far_back
    have hc : Le ((mirrorLine (retreat tR)).c.mul (mirrorLine (retreat tM)).d)
        ((mirrorLine (retreat tM)).c.mul (mirrorLine (retreat tR)).d) :=
      line_c_cross_mono (right_sample_nonnegative hn (by omega) (by omega)) (right_sample_nonnegative hn (by omega) (by omega))
        (right_cross_mono hn (by omega) (by omega) (by omega))
    exact radial_far_of_c_cross (a:=retreat tR) (b:=retreat tM) j (by omega) hc hFR

theorem middle_actual_radius {C A : Int} (j lo hi : Nat) (hlo : 0<lo) (hord : lo≤hi) (hhi : hi<subdivisions j)
    (hC : 1≤C) (hA : 0≤A) (hAC : 384*A≤C)
    (hFarL : farSq C (anchor 0 j) (point j lo))
    (hFarR : farSq C (anchor 1 j) (point j hi))
    {p w : Vec} (hp : p∈samples j lo (hi-lo)) (hw : Future w) (hwp : closeSq 192 w p) :
    ¬closeSq A (anchor 0 j) w ∧ ¬closeSq A (anchor 1 j) w := by
  have hf:=middle_samples_radius j lo hi hlo hord hhi hC hFarL hFarR hp
  obtain ⟨m,_,_,rfl⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (hi-lo) lo hp
  have hm:=point_valid j m
  have hpF:=sample_future hm.1 hm.2
  constructor <;> intro hn
  · have hh:=close_triangle (anchor_actual 0 j).2 hw hpF hn hwp
    exact not_close_far hf.1 (close_mono (anchor_actual 0 j).2 hpF (by omega) (by omega) hh)
  · have hh:=close_triangle (anchor_actual 1 j).2 hw hpF hn hwp
    exact not_close_far hf.2 (close_mono (anchor_actual 1 j).2 hpF (by omega) (by omega) hh)

end HyperbolicBugma.FermiMiddleRadius
