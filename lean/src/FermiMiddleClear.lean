import FermiHorizontalSplice
import FermiMarginMonotone
namespace HyperbolicBugma.FermiMiddleClear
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

theorem local_margin_equiv (B : Int) (t : LinePoint) (j : Nat) :
    margin B t (axis j) ↔ Lt ((Z (B*B)).mul (dot (localP t j) (localP t j)))
      (phi.mul (sq (localP t j).x)) := by
  unfold margin
  rw [localP_norm]
  have hx : (localP t j).x=t.s.mul (axis j).c := by unfold localP; rw [horizontal_local]
  rw [hx]

theorem middle_clear {C B L : Int} (j lo hi : Nat) (hlo : 0<lo) (hord : lo≤hi) (hhi : hi<subdivisions j)
    (hC : 1≤C) (hL : 0≤L) (hmargin : 384*L≤B) (hBC : B*B≤2*(C-1))
    (hFarL : farSq C (anchor 0 j) (point j lo)) (hFarR : farSq C (anchor 1 j) (point j hi))
    {p w : Vec} (hp : p∈samples j lo (hi-lo)) (hw : Future w) (hwp : closeSq 192 w p) :
    ∀ v : Vec,Future v→
      ((RoomSweep.inverseShift (southFrame j) v).x=Phi.zero∨(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero)→
      ¬closeSq L w v := by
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
  have hGapL := local_far_k tL j (by omega : 0<C) hFL
  have hGapR := local_far_k (retreat tR) j (by omega : 0<C) hFR
  have hGapR' : Lt ((Z C).mul (mirrorLine (retreat tR)).d) (localP (mirrorLine (retreat tR)) j).k := by
    rw [←mirror_local]
    exact hGapR
  have hML := (local_margin_equiv B tL j).mpr (localP_transverse tL j hBC hGapL)
  have hMR := (local_margin_equiv B (mirrorLine (retreat tR)) j).mpr (localP_transverse _ j hBC hGapR')
  have hML' : margin B tM (axis j) := left_margin_mono (by have h:=subdivisions_pos j; omega) (by omega) (by omega) (by omega) hML
  have hMR' : margin B (mirrorLine (retreat tM)) (axis j) :=
    right_margin_antimono (by have h:=subdivisions_pos j; omega) (by omega) (by omega) (by omega) hMR
  intro v hv hvort hWV
  have hpF : Future p := by rw [heM]; exact fermi_future _ _
  have hpV := close_triangle (K:=192) (L:=L) hpF hw hv (close_symm hwp) hWV
  have hpV' : closeSq B p v := close_mono hpF hv (by omega) (by omega) hpV
  rcases hvort with hx|hx
  · let F:=southFrame j
    have hF:=south_frame_valid j
    let a:=chartInv F false p
    let b:=chartInv F false v
    have ha : Future a:=chart_inv_future F hF false hpF
    have hb : Future b:=chart_inv_future F hF false hv
    have haEq : a=localP tM j := by unfold a chartInv mirror; rw [heM]; rfl
    have hM := (local_margin_equiv B tM j).mp hML'
    have hM' : Lt ((Z (B*B)).mul (dot a a)) (phi.mul (sq a.x)) := by rwa [haEq]
    have hfar := transverse_far ha hb (by exact mirror_x_axis false hx) hM'
    exact not_close_far hfar ((chart_inv_close F hF false (C:=B) (u:=p) (v:=v)).mpr hpV')
  · let F:=rightFrame j
    have hF:=right_frame_valid j
    let a:=chartInv F true p
    let b:=chartInv F true v
    have ha : Future a:=chart_inv_future F hF true hpF
    have hb : Future b:=chart_inv_future F hF true hv
    have haEq : a=localP (mirrorLine (retreat tM)) j := by unfold a F; rw [heM,right_chart_local]
    have hM := (local_margin_equiv B (mirrorLine (retreat tM)) j).mp hMR'
    have hM' : Lt ((Z (B*B)).mul (dot a a)) (phi.mul (sq a.x)) := by rwa [haEq]
    have hfar := transverse_far ha hb (by exact mirror_x_axis true hx) hM'
    exact not_close_far hfar ((chart_inv_close F hF true (C:=B) (u:=p) (v:=v)).mpr hpV')

end HyperbolicBugma.FermiMiddleClear
