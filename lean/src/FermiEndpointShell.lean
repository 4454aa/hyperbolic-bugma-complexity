import FermiShoulderShell
import FermiRightEndpoint
import FermiLeftEndpoint
import FermiHighRowShoulder
namespace HyperbolicBugma.FermiEndpointShell
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHighRowShoulder HyperbolicBugma.FermiLocalShoulder HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.FermiMirroredShoulder
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open HyperbolicBugma.FermiShoulderShell HyperbolicBugma.FermiRightEndpoint

theorem left_shoulder_shell (j m : Nat) (hj : 0<j) (hm0 : 0<m) (hm : m≤subdivisions j)
    {C B L : Int} (hC : 1≤C) (hL : 0≤L) (hmargin : 4096*L≤B)
    (hBC : B*B≤2*(C-1)) (hf : farSq C (anchor 0 j) (point j m)) :
    ∃ k xs,Route originalEdge (nearest (point j m)) (shift (southFrame j) (eastCenter k)) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         (∀ v : Vec,Future v→(RoomSweep.inverseShift (southFrame j) v).x=Phi.zero→¬closeSq L w v) ∧
         (∀ K : Int,0≤K→closeSq K (southFrame j).c0 (point j m)→closeSq (1024*K) (southFrame j).c0 w) ∧
         (∀ K : Int,0≤K→farSq (1024*K) (southFrame j).c0 (point j m)→¬closeSq K (southFrame j).c0 w) := by
  let t:=boostSample (subdivisions j) m (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have he : point j m=fermi t (axis j) := point_direct j m hm
  have hloc : chartInv (southFrame j) false (point j m)=localP t j := by unfold chartInv mirror; rw [he]; rfl
  have hT : t.s.positive=true := step_s_pos (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have hfar' : farSq C (anchor 0 j) (fermi t (axis j)) := by rwa [←he]
  have hgap := local_far_k t j (by omega : 0<C) hfar'
  have htrans := localP_transverse t j hBC hgap
  have hvalid:=point_valid j m
  exact either_shoulder_shell (southFrame j) (south_frame_valid j) false (point j m)
    (sample_future hvalid.1 hvalid.2) hvalid.2
    (by rw [hloc]; exact localP_x _ j hT)
    (by rw [hloc]; exact local_y_neg _ j hT hj) hL hmargin (by rwa [hloc])


theorem right_shoulder_shell (j m : Nat) (hj : 0<j) (hm : m<subdivisions j)
    {C B L : Int} (hC : 1≤C) (hL : 0≤L) (hmargin : 4096*L≤B)
    (hBC : B*B≤2*(C-1)) (hf : farSq C (anchor 1 j) (point j m)) :
    ∃ k xs,Route originalEdge (nearest (point j m)) (chartMap (rightFrame j) true (eastCenter k)) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         (∀ v : Vec,Future v→(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero→¬closeSq L w v) ∧
         (∀ K : Int,0≤K→closeSq K (rightFrame j).c0 (point j m)→closeSq (1024*K) (rightFrame j).c0 w) ∧
         (∀ K : Int,0≤K→farSq (1024*K) (rightFrame j).c0 (point j m)→¬closeSq K (rightFrame j).c0 w) := by
  let t:=boostSample (subdivisions j) m (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have he : point j m=fermi t (axis j) := point_direct j m (by omega)
  have hloc : chartInv (rightFrame j) true (point j m)=localP (mirrorLine (retreat t)) j := by rw [he,right_chart_local]
  have hT : (mirrorLine (retreat t)).s.positive=true := right_local_x_positive (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have hfar' : farSq C (anchor 1 j) (fermi t (axis j)) := by rwa [←he]
  have htFar := right_far_transfer j t hfar'
  have hgap := local_far_k (retreat t) j (by omega : 0<C) htFar
  have hgap' : Lt ((Z C).mul (mirrorLine (retreat t)).d) (localP (mirrorLine (retreat t)) j).k := by
    rw [←mirror_local]
    exact hgap
  have htrans := localP_transverse (mirrorLine (retreat t)) j hBC hgap'
  have hvalid:=point_valid j m
  apply either_shoulder_shell (rightFrame j) (right_frame_valid j) true (point j m)
    (sample_future hvalid.1 hvalid.2) hvalid.2
  · rw [hloc]
    exact localP_x _ j hT
  · rw [hloc]
    exact local_y_neg _ j hT hj
  · exact hL
  · exact hmargin
  · rwa [hloc]

end HyperbolicBugma.FermiEndpointShell
