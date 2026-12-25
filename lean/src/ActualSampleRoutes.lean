import ActualSamplePair

namespace HyperbolicBugma.ActualSampleRoutes
set_option maxHeartbeats 2000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization

/-- Every consecutive sample pair is assigned an actual route, consistently
    reusing the chosen center of a shared sample.  The total number of
    cells, before opening constant-size rooms, is linear in sample count. -/
theorem route_sample_list {p q : Vec} {samples : List Vec}
    (r : Route (closeSq 3) p q samples)
    (chooseCenter : Vec→Vec)
    (hc : ∀ s∈samples, Future s ∧ (chooseCenter s).k.positive=true ∧
      dot (chooseCenter s) (chooseCenter s)=Phi.one ∧ closeSq 2 s (chooseCenter s)) :
    ∃ xs, Route originalEdge (chooseCenter p) (chooseCenter q) xs ∧
      xs.length≤samples.length*localBudget ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ ∃ s∈samples, closeSq 192 w s := by
  induction r with
  | single p =>
    obtain ⟨hp,hkp,hn,hr⟩ := hc p (by simp)
    refine ⟨[chooseCenter p],Route.single _,by simp only [List.length_singleton,Nat.one_mul]; exact Nat.succ_le_succ (Nat.zero_le _),?_⟩
    intro w hw
    have he : w=chooseCenter p := by simpa using hw
    subst w
    have hF := center_future hn hkp
    exact ⟨hn,hF,p,by simp,close_mono hF hp (by decide) (by decide) (close_symm hr)⟩
  | @cons p u q samples he r ih =>
    obtain ⟨hp,hpk,hpn,hpc⟩:=hc p (by simp)
    obtain ⟨hu,huk,hun,huc⟩:=hc u (by simp [route_start r])
    obtain ⟨as,ha,hla,hma⟩:=original_sample_pair hp hu hpk huk hpn hun hpc huc he
    obtain ⟨bs,hb,hlb,hmb⟩:=ih (fun s hs=>hc s (List.mem_cons_of_mem _ hs))
    obtain ⟨xs,hx,hl,hm⟩:=route_append ha hb
    refine ⟨xs,hx,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro w hw
      rcases hm w hw with ha|hb
      · obtain ⟨hwn,hwF,hwu⟩:=hma w ha
        exact ⟨hwn,hwF,u,by simp [route_start r],hwu⟩
      · obtain ⟨hwn,hwF,s,hs,hws⟩:=hmb w hb
        exact ⟨hwn,hwF,s,List.mem_cons_of_mem _ hs,hws⟩

/-- If two distinct sampled branches are separated by an exact B-bound
    and centers stay within the fixed sample tube radius, the branches
    cannot share a center. This is a direct consequence of the proven
    field metric comparisons, not a visual or geometric assumption. -/
theorem distinct_route_centers {p q u v : Vec} (hp : Future p) (hq : Future q)
    (hu : Future u) (hv : Future v) (hup : closeSq 192 u p) (hvq : closeSq 192 v q)
    (hfar : farSq (2*192*192) p q) : u≠v := by
  intro he
  subst v
  exact not_close_far hfar (close_triangle hp hu hq (close_symm hup) hvq)

end HyperbolicBugma.ActualSampleRoutes
