import RootRepresentatives
import ReferenceDistance
import DestinationReflect
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem single_owner_checked :
    (List.range 64).all (fun i=>((ownerGroup i==some 6)==([20,21,28,29].contains i)))=true := by native_decide

theorem single_owner {i : Nat} (hi : i<64) (h : ownerGroup i=some 6) : i∈([20,21,28,29]:List Nat) := by
  have hh:=List.all_eq_true.mp single_owner_checked i (List.mem_range.mpr hi)
  simpa [h,List.contains_iff_mem] using hh

theorem rep_ready {kind : WindowKind} {T : Network}
    (hT : periodicReference=some T) (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (hc : classOK kind l k r=true) :
    check (table T (2*(8*l+k)+r)) (special T) (next T (2*(8*l+k)+r))=true ∧
      ∀ u,present (table T (2*(8*l+k)+r)) u=true→RootChartReady kind T (2*(8*l+k)+r) u := by
  obtain ⟨gi,hgi,hclass⟩:=classOK_extract hc
  have hroot : 2*(8*l+k)+r<64 := by omega
  cases kind with
  | first=>
    obtain ⟨hg,hq⟩:=first_group_ready hclass
    exact checked_reference_ready hT hcheck hroot hgi hg hq
  | middle j=>
    obtain ⟨hg,hq⟩:=middle_group_ready hclass j
    exact checked_reference_ready hT hcheck hroot hgi hg hq
  | single j=>
    have he : gi=6 := by simpa [repClass,singleGroups] using hclass
    subst gi
    exact single_reference_ready hT hcheck hsingle (single_owner hroot hgi)
  | last=>
    obtain ⟨hg,hq⟩:=last_group_ready hclass
    exact checked_reference_ready hT hcheck hroot hgi hg hq

theorem all_root_ready {n l k r : Nat} {T : Network}
    (hT : periodicReference=some T) (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) (hl : l<n) (hk : k<8) (hr : r<2) :
    let rep:=rootRep n l k
    let root:=2*(8*rep.layer+k)+r
    check (table T root) (special T) (next T root)=true ∧
      ∀ u,present (table T root) u=true→RootChartReady rep.kind T root u :=
  rep_ready hT hcheck hsingle (rootRep_geometry hn hl).1 hk hr (rootRep_class hk hr)

/-- For every actual root and every output cut there is an exact reference
root. The new cut must be the image of a reference cut, and shortest
distances as well as unreachable cases are inherited. -/
theorem all_walks_to_port {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r l' k' r' d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (hl' : l'<n) (hk' : k'<8) (hr' : r'<2) :
    let rep:=rootRep n l k
    let root:=2*(8*rep.layer+k)+r
    FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) U.ports[2*(8*l'+k')+r']! d ↔
      ∃ a,a<4 ∧ rep.kind.allowedLayer a ∧ rep.kind.layerImage n a=l' ∧
        FastDistances.Walk (next T root) (special T) T.ports[2*(8*a+k')+r']! d := by
  dsimp only
  let rep:=rootRep n l k
  have g:=rootRep_geometry hn hl (k:=k)
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  constructor
  · intro w
    have w' : FastDistances.Walk (next U (2*(8*rep.kind.layerImage n rep.layer+k)+r)) (special U)
        U.ports[2*(8*l'+k')+r']! d := by rw [g.2.2.2]; exact w
    exact root_chart_reachable_reflect hT hU hn g.2.1 g.1 hk hr g.2.2.1
      hready.1 hready.2 hl' hk' hr' w'
  · rintro ⟨a,ha,hallow,himage,w⟩
    have hv:=normal_root_query hT ha hk' hr' hallow
    have h := periodic_walk_chart hT hU hn g.2.1 g.1 hk hr g.2.2.1
      hready.1 hready.2 (Or.inr (Or.inr hv)) d
    have ww:=h.mpr w
    rw [← networkMap_port hT hU hn g.2.1 ha hk' hr' hallow,
        himage,g.2.2.2] at ww
    exact ww

end HyperbolicBugma.GlobalTransport
