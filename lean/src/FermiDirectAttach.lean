import FermiAxisNearest
import FermiNearestRoute
import FiniteRouteList
namespace HyperbolicBugma.FermiDirectAttach
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.ComputableNearest
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualRoomSeparation

theorem bounded_center_join {u v : Vec} {M : Nat} (hM : 0<M)
    (hu : Future u) (hv : Future v) (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (h : closeSq M u v) :
    ∃ xs,Route originalEdge u v xs ∧ xs.length≤(2*bound M+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq M w v := by
  have hle : Le (dot u v) (Z M) := close_center_le hu hv hun hvn (by omega) h
  obtain ⟨ds,hds⟩:=actual_center hvn hv.1
  have huBall : u∈ballAt ds M := by
    apply ballAt_spec.mpr
    refine ⟨hun,hu.1,?_⟩
    rw [hds,TailSeparation.dot_swap v u]
    have hh:=nn_not_negative hle
    rwa [neg_sub_swap] at hh
  obtain ⟨n,hn,hpath⟩:=original_route_in_ball (target:=ds) (M:=M) (u:=u) huBall
  obtain ⟨xs,hxs,hlen,hlast⟩:=DescentRouting.path_to_enumeration hpath
  obtain ⟨hroute,hm⟩:=finite_path_route hxs hlast
  rw [hds] at hroute
  refine ⟨xs,route_actual hroute,by rw [hlen]; exact Nat.add_le_add_right hn 1,?_⟩
  intro w hw
  have hwb:=hm w hw
  obtain ⟨hwn,_,_⟩:=ballAt_spec.mp hwb
  obtain ⟨hwF,hwM⟩:=close_ball_member hwb
  rw [hds] at hwM
  exact ⟨hwn,hwF,hwM⟩

/-- The first axis crossing is rejoined to an actual straight lattice
    ray by a bounded finite original route. -/
theorem attach_axis_center (p u : Vec) (hp : Future p)
    (hu : Future u) (hun : dot u u=Phi.one) (hnear : closeSq 2 p u) (n : Nat)
    (h : closeSq 8 p (eastCenter n)) :
    ∃ xs,Route originalEdge u (eastCenter n) xs ∧
      xs.length≤(2*bound 32+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq 512 w p := by
  have hv:=valid_center_future (east_frame_valid n)
  have hvn:=valid_center_norm (east_frame_valid n)
  have hc : closeSq 32 u (eastCenter n) := close_triangle hu hp hv (close_symm hnear) h
  obtain ⟨xs,hxs,hlen,hs⟩:=bounded_center_join (u:=u) (v:=eastCenter n) (M:=32) (by decide) hu hv hun hvn hc
  refine ⟨xs,hxs,hlen,?_⟩
  intro w hw
  obtain ⟨hwn,hwF,hwc⟩:=hs w hw
  exact ⟨hwn,hwF,close_triangle hwF hv hp hwc (close_symm h)⟩

end HyperbolicBugma.FermiDirectAttach
