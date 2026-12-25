import FermiHorizontalRadial
import CutArmRay

namespace HyperbolicBugma.FermiHorizontalEnds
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
open HyperbolicBugma.FermiEndpointShell HyperbolicBugma.FermiMiddleClear HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts


open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiMiddleRadius


open HyperbolicBugma.FermiHorizontalRadial
open HyperbolicBugma.CutArmRay (endpoint_mem)
theorem horizontal_radial_exterior_endpoints {C B L D G A : Int} {k j : Nat}
    (hC : 1≤C) (hj0 : 0<j) (hk : 2*(2*(2*C*3)*(2*C*3))<(2:Int)^k) (hj : 2*k≤j)
    (hL : 0≤L) (hmargin : 4096*L≤B) (hBC : B*B≤2*(C-1))
    (hD : 1≤D) (hkD : 2*D<(2:Int)^k) (hG : G*G≤2*(D-1))
    (hOpp : 2*(6144*C)*L≤G)
    (hA : 0≤A) (hAC : 1024*A≤C) (hAD : 2*(6144*C)*A≤D) :
    ∃ n m xs,Route originalEdge (shift (southFrame j) (eastCenter n))
      (chartMap (rightFrame j) true (eastCenter m)) xs ∧
      closeSq (6144*C) (anchor 0 j) (shift (southFrame j) (eastCenter n)) ∧
      closeSq (6144*C) (anchor 1 j) (chartMap (rightFrame j) true (eastCenter m)) ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        (∀ v : Vec,Future v→
          ((RoomSweep.inverseShift (southFrame j) v).x=Phi.zero∨(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero)→
          ¬closeSq L w v) ∧
        ((∃ p∈samples j 0 (subdivisions j),closeSq 192 w p) ∨
          closeSq (6144*C) (anchor 0 j) w ∨ closeSq (6144*C) (anchor 1 j) w) ∧
        (¬closeSq A (anchor 0 j) w) ∧ (¬closeSq A (anchor 1 j) w) := by
  obtain ⟨lo,hi,hlo,hord,hhi,hFarL,hNearL,hFarR,hNearR,_,_⟩:=horizontal_trim hC hk hj
  obtain ⟨n,ys,hys,hym⟩:=left_shoulder_shell j lo hj0 hlo (by omega) hC hL hmargin hBC hFarL
  obtain ⟨m,right,hright,hrm⟩:=right_shoulder_shell j hi hj0 hhi hC hL hmargin hBC hFarR
  obtain ⟨left,hleft,hlm⟩:=route_reverse hys
  obtain ⟨mid,hmid,_,hmm⟩:=subroute j lo hi (by omega) (by omega)
  obtain ⟨hLM,_,hLMmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hleft hmid
  obtain ⟨hAll,_,hAllmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hLM hright
  have hAB:=high_row_endpoint hD hkD hj
  have hnon : 0≤2*(6144*C)*L := Int.mul_nonneg (by omega) hL
  have hnonA : 0≤2*(6144*C)*A := Int.mul_nonneg (by omega) hA
  rw [show 2*C*3=6*C by omega] at hNearL hNearR
  have pFL :=sample_future (point_valid j lo).1 (point_valid j lo).2
  have pFR :=sample_future (point_valid j hi).1 (point_valid j hi).2
  have hFarLA :=far_mono_bound (by omega : 0≤1024*A) hAC (anchor_actual 0 j).2 pFL hFarL
  have hFarRA :=far_mono_bound (by omega : 0≤1024*A) hAC (anchor_actual 1 j).2 pFR hFarR
  have hleftEnd : closeSq (6144*C) (anchor 0 j) (shift (southFrame j) (eastCenter n)) := by
    have hh:=(hym _ (endpoint_mem hys)).2.2.2.1 (6*C) (by omega) (by rw [south_center]; exact hNearL)
    simpa only [south_center,show (1024:Int)*(6*C)=6144*C by omega] using hh
  have hrightEnd : closeSq (6144*C) (anchor 1 j) (chartMap (rightFrame j) true (eastCenter m)) := by
    have hh:=(hrm _ (endpoint_mem hright)).2.2.2.1 (6*C) (by omega) (by rw [right_frame_center]; exact hNearR)
    simpa only [right_frame_center,show (1024:Int)*(6*C)=6144*C by omega] using hh
  refine ⟨n,m,_,hAll,hleftEnd,hrightEnd,?_⟩
  intro w hw
  rcases hAllmem w hw with hLm|hr
  · rcases hLMmem w hLm with hl|hm
    · obtain ⟨hwn,hwF,hclear,hclose,hfar⟩:=hym w (hlm w hl)
      have hnear : closeSq (6144*C) (anchor 0 j) w := by
        have h:=hclose (6*C) (by omega) (by rw [south_center]; exact hNearL)
        rwa [south_center,show (1024:Int)*(6*C)=6144*C by omega] at h
      have hfL : ¬closeSq A (anchor 0 j) w := by
        rw [←south_center]
        exact hfar A hA (by rw [south_center]; exact hFarLA)
      have hfR : ¬closeSq A (anchor 1 j) w := by
        intro hc
        have h:=close_triangle (anchor_actual 0 j).2 hwF (anchor_actual 1 j).2 hnear (close_symm hc)
        exact not_close_far hAB (close_mono (anchor_actual 0 j).2 (anchor_actual 1 j).2 hnonA hAD h)
      refine ⟨hwn,hwF,?_,Or.inr (Or.inl hnear),hfL,hfR⟩
      intro v hv haxis hwv
      rcases haxis with hx|hx
      · exact hclear v hv hx hwv
      · have hfar:=left_anchor_opposite_clear j hD hG hAB hv hx
        have hclose:=close_triangle (anchor_actual 0 j).2 hwF hv hnear hwv
        exact not_close_far hfar (close_mono (anchor_actual 0 j).2 hv hnon hOpp hclose)
    · obtain ⟨hwn,hwF,p,hp,hwp⟩:=hmm w hm
      obtain ⟨hfl,hfr⟩:=middle_actual_radius j lo hi hlo (by omega) hhi hC hA (by omega) hFarL hFarR hp hwF hwp
      refine ⟨hwn,hwF,middle_clear j lo hi hlo (by omega) hhi hC hL (by omega) hBC hFarL hFarR hp hwF hwp,?_,hfl,hfr⟩
      apply Or.inl
      obtain ⟨r,hr0,hr1,rfl⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (hi-lo) lo hp
      exact ⟨_,full_sample_mem (point j) (subdivisions j) 0 r (by omega) (by omega),hwp⟩
  · obtain ⟨hwn,hwF,hclear,hclose,hfar⟩:=hrm w hr
    have hnear : closeSq (6144*C) (anchor 1 j) w := by
      have h:=hclose (6*C) (by omega) (by rw [right_frame_center]; exact hNearR)
      rwa [right_frame_center,show (1024:Int)*(6*C)=6144*C by omega] at h
    have hfR : ¬closeSq A (anchor 1 j) w := by
      rw [←right_frame_center]
      exact hfar A hA (by rw [right_frame_center]; exact hFarRA)
    have hfL : ¬closeSq A (anchor 0 j) w := by
      intro hc
      have h:=close_triangle (anchor_actual 0 j).2 hwF (anchor_actual 1 j).2 hc (close_symm hnear)
      have he : 2*A*(6144*C)=2*(6144*C)*A := by ac_rfl
      rw [he] at h
      exact not_close_far hAB (close_mono (anchor_actual 0 j).2 (anchor_actual 1 j).2 hnonA hAD h)
    refine ⟨hwn,hwF,?_,Or.inr (Or.inr hnear),hfL,hfR⟩
    intro v hv haxis hwv
    rcases haxis with hx|hx
    · have hfar:=right_anchor_opposite_clear j hD hG hAB hv hx
      have hclose:=close_triangle (anchor_actual 1 j).2 hwF hv hnear hwv
      exact not_close_far hfar (close_mono (anchor_actual 1 j).2 hv hnon hOpp hclose)
    · exact hclear v hv hx hwv


end HyperbolicBugma.FermiHorizontalEnds
