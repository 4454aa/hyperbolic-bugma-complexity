import GeneralReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000
/-- Every prefix, not just a cut-to-cut path, reflects to the finite
reference chart. This supplies the reachable ordinary poses required
by the stock and terminal neighborhood checks. -/
theorem all_prefix_chart {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r u d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) u d) :
    let rep:=rootRep n l k
    let root:=2*(8*rep.layer+k)+r
    ∃ v,FastDistances.Walk (next T root) (special T) v d ∧
      RootChartReady rep.kind T root v ∧ networkMap rep.kind n T U v=u := by
  dsimp only
  let rep:=rootRep n l k
  have g:=rootRep_geometry hn hl (k:=k)
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  let f:=networkMap rep.kind n T U
  have hm := fun a h=>root_next_chart hT hU hn g.2.1 g.1 hk hr g.2.2.1 (hready.2 a h)
  have hclosed:=checked_present_closed hready.1
  have hroot:=checked_present_root hready.1
  have himage : rep.kind.layerImage n rep.layer=l:=g.2.2.2
  have w' : FastDistances.Walk (next U (2*(8*(rep.kind.layerImage n rep.layer)+k)+r)) (f (special T)) u d := by
    rw [himage]
    simpa only [f,networkMap_special] using w
  obtain ⟨v,hv,he,ww⟩:=walk_chart_reflect hclosed hm hroot w'
  exact ⟨v,ww,hready.2 v hv,he⟩

theorem ready_ordinary {kind : WindowKind} {n : Nat} {T U : Network} {r u v : Nat}
    (h : RootChartReady kind T r v) (he : networkMap kind n T U v=u) (hu : u<special U) :
    v<special T ∧ kind.query (pFrames 4)[v/4]!.c0 ∧
      (T.cut[v/4]!.isSome=false→∀ x∈queries refAtlas v,kind.query x) := by
  unfold RootChartReady at h
  split at h
  · rename_i hv
    rw [hv,networkMap_special] at he
    omega
  · split at h
    · rename_i hv
      rw [hv,networkMap_win] at he
      unfold win at he
      omega
    · exact h
end HyperbolicBugma.GlobalTransport
