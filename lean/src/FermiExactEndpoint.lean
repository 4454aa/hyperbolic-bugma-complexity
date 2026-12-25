import FermiNearestRoute

namespace HyperbolicBugma.FermiExactEndpoint
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.AllCenters HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.ComputableNearest

/-- At an exact scaled original lattice point, the executable
    nearest-center selector must return the original center itself.
    The proof uses the existing strict actual-neighbor descent, which
    avoids invoking any equality case of a continuum metric. -/
theorem nearest_exact_scaled {c : Phi} (hc : c.positive=true)
    {u : Vec} (hun : dot u u=Phi.one) (hup : u.k.positive=true)
    (hp : (Vec.scale c u).k.positive=true)
    (hn : NN ((dot (Vec.scale c u) (Vec.scale c u)).sub Phi.one)) :
    nearest (Vec.scale c u)=u := by
  let p:=Vec.scale c u
  obtain ⟨v,hv,hmem,hvo,hmin⟩:=select_exists p
  have hnear : nearest p=v := by unfold nearest; simp [hv]
  change nearest p=u
  rw [hnear]
  apply Classical.byContradiction
  intro hne
  obtain ⟨hvn,hvp,_⟩:=candidate_spec.mp hmem
  obtain ⟨w,hwn,hwp,_,hcl⟩:=actual_improving_edge hvn hvp hun hup hne
  have hlt : Lt (dot p w) (dot p v) := by
    unfold p
    rw [dot_scale_left,dot_scale_left]
    exact lt_mul_left hcl hc
  have hwo := le_trans (lt_le hlt) hvo
  have hw:=cutoff_closer p w hwn hwp hp hn hwo
  have hh:=hmin w hw
  have hf:=nn_not_negative hh
  unfold Lt at hlt
  rw [neg_sub_swap] at hf
  simp_all

end HyperbolicBugma.FermiExactEndpoint
