import FermiDirectAttach
import ActualRoomSeparation

namespace HyperbolicBugma.FermiAnyChartAttach
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiDirectAttach HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.FermiEdges
open HyperbolicBugma.RoomSweep

theorem local_future (F : Frame) (hF : frameValid F) {u : Vec} (hu : Future u) :
    Future (inverseShift F u) := by
  refine ⟨?_,?_⟩
  · change (dot F.c0 u).positive=true
    exact future_product (valid_center_future hF) hu
  · rw [inverse_preserves_dot F hF.1]
    exact hu.2

theorem shift_close (F : Frame) (hF : frameValid F) {u v : Vec} {C : Int} :
    closeSq C (shift F u) (shift F v) ↔ closeSq C u v := by
  unfold closeSq
  rw [dot_shift F u v hF.1,dot_shift F u u hF.1,dot_shift F v v hF.1]

theorem shift_edge (F : Frame) (hF : frameValid F) {u v : Vec} (he : originalEdge u v) :
    originalEdge (shift F u) (shift F v) := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data he
  apply dot_originalEdge
  · rwa [dot_shift F _ _ hF.1]
  · exact (shift_future F hF (center_future hu hup)).1
  · rwa [dot_shift F _ _ hF.1]
  · exact (shift_future F hF (center_future hv hvp)).1
  · rwa [dot_shift F _ _ hF.1]

/-- An actual chart axis endpoint, transformed by any valid local
    room frame, adjoins a straight ray of that frame by a uniform
    bounded-size actual route. Nearest need not commute with the frame;
    this theorem uses the real selected center in global coordinates. -/
theorem attach_remote_axis (F : Frame) (hF : frameValid F)
    (u : Vec) (hu : Future u) (hn : NN ((dot u u).sub Phi.one))
    (hy : (inverseShift F u).y=Phi.zero)
    (hx : NN (inverseShift F u).x) :
    ∃ k xs,Route originalEdge (nearest u) (shift F (eastCenter k)) xs ∧
      xs.length≤(2*bound 8+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq 32 w u := by
  let a:=inverseShift F u
  have ha : Future a:=local_future F hF hu
  have hna : NN ((dot a a).sub Phi.one) := by unfold a; rwa [inverse_preserves_dot F hF.1]
  obtain ⟨k,hk⟩:=east_axis_nearest a ha hna hy hx
  let v:=shift F (eastCenter k)
  have hv : Future v:=shift_future F hF (valid_center_future (east_frame_valid k))
  have hvn : dot v v=Phi.one := by unfold v; rw [dot_shift F _ _ hF.1]; exact valid_center_norm (east_frame_valid k)
  have hnear : closeSq 2 u v := by
    have h: closeSq 2 (shift F a) (shift F (eastCenter k)):=(shift_close F hF (C:=2) (u:=a) (v:=eastCenter k)).mpr hk
    unfold a at h
    rwa [inverseShift_right F u hF.1] at h
  have hs:=nearest_spec hu.1 hn
  have hnearF:=center_future hs.2.1 hs.1
  have hc : closeSq 8 (nearest u) v:=close_triangle (K:=2) (L:=2) (a:=nearest u) (b:=u) (c:=v) hnearF hu hv (close_symm hs.2.2) hnear
  obtain ⟨xs,hxs,hlen,hx'⟩:=bounded_center_join (M:=8) (u:=nearest u) (v:=v) (by decide : 0<8) hnearF hv hs.2.1 hvn hc
  refine ⟨k,xs,hxs,hlen,?_⟩
  intro w hw
  obtain ⟨hwn,hwF,hc⟩:=hx' w hw
  exact ⟨hwn,hwF,close_triangle (K:=8) (L:=2) (a:=w) (b:=v) (c:=u) hwF hv hu hc (close_symm hnear)⟩

end HyperbolicBugma.FermiAnyChartAttach
