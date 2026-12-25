import GuardStepAudit19
import CutArmProtectedBundle
import ModuleTailAudit
namespace HyperbolicBugma.ProtectedQueryCoverage
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GuardGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.TailData
open HyperbolicBugma.PhiInequalities HyperbolicBugma.AddressCoefficients HyperbolicBugma.FieldMetric HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone HyperbolicBugma.ActualNearest
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def lockOpen : List Vec := HyperbolicBugma.LongLock.cells.map Frame.c0
def crossOpen : List Vec := HyperbolicBugma.CrossingTransport.crossingCells.map Frame.c0


def queryGuard77 (v : Vec) : Bool :=
  decide (dot v v=Phi.one) && v.k.positive && !((v.k.sub (Z (2^77))).positive)

theorem lock_query_covered :
    (lockQList19.all queryGuard77)=true := by native_decide

theorem cross_query_covered :
    (crossQList19.all queryGuard77)=true := by native_decide

theorem query_guard_bound {v : Vec} (h : queryGuard77 v=true) :
    Future v ∧ closeSq (2^77) unitK v := by
  simp only [queryGuard77,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,hp⟩,hf⟩:=h
  have hF:=center_future hn hp
  refine ⟨hF,center_le_close unitK_future hF (by decide) hn (by decide) ?_⟩
  unfold Le
  rw [TailSeparation.dot_swap,dot_unit_right]
  exact nn_sub_from_not_greater (by cases he : (v.k.sub (Z (2^77))).positive <;> simp_all)

theorem lock_query_bound {q : Vec} (hq : lockQ19 q) : Future q ∧ closeSq (2^77) unitK q :=
  query_guard_bound (List.all_eq_true.mp lock_query_covered _ hq)

theorem cross_query_bound {q : Vec} (hq : crossQ19 q) : Future q ∧ closeSq (2^77) unitK q :=
  query_guard_bound (List.all_eq_true.mp cross_query_covered _ hq)

/-- All centers in the native query region are far from an external
    annulus center. Even a radius-five open neighborhood of the latter
    cannot change a protected query. -/
theorem query_clear_of_radial {q u : Vec} (hq : Future q ∧ closeSq (2^77) unitK q)
    (hu : Future u) (huf : ¬closeSq (2^88) unitK u) : ¬closeSq (4^5) q u := by
  intro h
  have hh:=close_triangle unitK_future hq.1 hu hq.2 h
  exact huf (by simpa only [show (2:Int)*(2^77)*(4^5)=2^88 by decide] using hh)

theorem lock_sentinel_query_free :
    !(lockQList19.contains HyperbolicBugma.CrossingTransport.sentinel.c0)=true ∧
    !(lockQList19.contains HyperbolicBugma.CrossingTransport.sentinelHeart.c0)=true := by native_decide

theorem cross_sentinel_query_free :
    !(crossQList19.contains HyperbolicBugma.CrossingTransport.sentinel.c0)=true ∧
    !(crossQList19.contains HyperbolicBugma.CrossingTransport.sentinelHeart.c0)=true := by native_decide

end HyperbolicBugma.ProtectedQueryCoverage
