import FieldMetric
import ActualCenterRoute
import MetricDiscretization

namespace HyperbolicBugma.ActualSampleRoutes
set_option maxHeartbeats 2000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization

/-- Explicit, center-independent local route budget for adjacent chart samples. -/
def localBudget : Nat := (2*bound 48+1)^6+1

theorem originalAdj_spec {u v : Vec} : originalAdj u v=true ↔ originalEdge u v := by
  classical
  unfold originalAdj
  constructor <;> intro h
  · exact @of_decide_eq_true (originalEdge u v) _ h
  · exact @decide_eq_true (originalEdge u v) _ h

theorem route_actual {u v : Vec} {xs : List Vec}
    (h : Route (fun a b=>originalAdj a b=true) u v xs) : Route originalEdge u v xs := by
  induction h with
  | single a => exact Route.single _
  | cons h r ih => exact Route.cons (originalAdj_spec.mp h) ih

/-- Actual route between two selected centers of consecutive field samples.
    All its original lattice cells are controlled by one constant exact
    metric radius around the latter sample. -/
theorem original_sample_pair_general {p q u v : Vec} {M : Nat} (hM : 48≤M)
    (hp : Future p) (hq : Future q) (hup : u.k.positive=true) (hvp : v.k.positive=true)
    (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hu : closeSq 2 p u) (hv : closeSq 2 q v) (hclose : closeSq 3 p q) :
    ∃ xs, Route originalEdge u v xs ∧ xs.length≤(2*bound M+1)^6+1 ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ closeSq (4*(M:Int)) w q := by
  have huF := center_future hun hup
  have hvF := center_future hvn hvp
  have h12 := close_triangle huF hp hq (close_symm hu) hclose
  have h48 := close_triangle huF hq hvF h12 hv
  have hMclose : closeSq M u v := close_mono huF hvF (by decide) (by omega) h48
  have hle : Le (dot u v) (Z M) := close_center_le huF hvF hun hvn (by omega) hMclose
  obtain ⟨ds,hds⟩:=actual_center hvn hvp
  have huBall : u∈ballAt ds M := by
    apply ballAt_spec.mpr
    refine ⟨hun,hup,?_⟩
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
  obtain ⟨hwn,hwp,_⟩:=ballAt_spec.mp hwb
  obtain ⟨hwF,hw48⟩:=close_ball_member hwb
  rw [hds] at hw48
  have hh:=close_triangle hwF hvF hq hw48 (close_symm hv)
  have he : 2*(M:Int)*2=4*(M:Int) := by omega
  rw [he] at hh
  exact ⟨hwn,hwF,hh⟩

theorem original_sample_pair {p q u v : Vec}
    (hp : Future p) (hq : Future q) (hup : u.k.positive=true) (hvp : v.k.positive=true)
    (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hu : closeSq 2 p u) (hv : closeSq 2 q v) (hclose : closeSq 3 p q) :
    ∃ xs, Route originalEdge u v xs ∧ xs.length≤localBudget ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ closeSq 192 w q := by
  exact original_sample_pair_general (M:=48) (by omega) hp hq hup hvp hun hvn hu hv hclose

end HyperbolicBugma.ActualSampleRoutes
