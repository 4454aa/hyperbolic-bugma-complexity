import FermiAnyChartAttach
import ActualArmTransport

namespace HyperbolicBugma.FermiNearestRelocation
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiDirectAttach HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.FermiAnyChartAttach

theorem local_close (F : Frame) (hF : frameValid F) {u v : Vec} {C : Int} :
    closeSq C (RoomSweep.inverseShift F u) (RoomSweep.inverseShift F v) ↔ closeSq C u v := by
  unfold closeSq
  rw [inverse_preserves_dot F hF.1,inverse_preserves_dot F hF.1,inverse_preserves_dot F hF.1]

/-- A nearest selection in a local coordinate frame can be carried to
    the actual globally selected center by a bounded original lattice
    path, even if there is a nearest tie. Thus local construction
    proofs never assume that the selector is equivariant. -/
theorem nearest_frame_join (F : Frame) (hF : frameValid F)
    (u : Vec) (hu : Future u) (hn : NN ((dot u u).sub Phi.one)) :
    ∃ xs,Route originalEdge (nearest u) (shift F (nearest (RoomSweep.inverseShift F u))) xs ∧
      xs.length≤(2*bound 8+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq 32 w u := by
  let a:=RoomSweep.inverseShift F u
  have ha := local_future F hF hu
  have hna : NN ((dot a a).sub Phi.one) := by unfold a; rwa [inverse_preserves_dot F hF.1]
  have hs:=nearest_spec ha.1 hna
  let b:=nearest a
  have hb : Future b:=center_future hs.2.1 hs.1
  let v:=shift F b
  have hv := shift_future F hF hb
  have hvn : dot v v=Phi.one := by unfold v; rw [dot_shift F _ _ hF.1]; exact hs.2.1
  have hnear : closeSq 2 u v := by
    have h: closeSq 2 (shift F a) (shift F b):=(FermiAnyChartAttach.shift_close F hF (C:=2) (u:=a) (v:=b)).mpr hs.2.2
    unfold a at h
    rwa [inverseShift_right F u hF.1] at h
  have hg:=nearest_spec hu.1 hn
  have hgF:=center_future hg.2.1 hg.1
  have hc : closeSq 8 (nearest u) v := close_triangle (K:=2) (L:=2) hgF hu hv (close_symm hg.2.2) hnear
  obtain ⟨xs,hxs,hlen,hmem⟩:=bounded_center_join (M:=8) (u:=nearest u) (v:=v) (by decide) hgF hv hg.2.1 hvn hc
  refine ⟨xs,hxs,hlen,?_⟩
  intro w hw
  obtain ⟨hwn,hwF,hwc⟩:=hmem w hw
  exact ⟨hwn,hwF,close_triangle (K:=8) (L:=2) hwF hv hu hwc (close_symm hnear)⟩

end HyperbolicBugma.FermiNearestRelocation
