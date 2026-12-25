import WireEdgeTopology
import PackedLabels
namespace HyperbolicBugma.IncidentLabels
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes
open HyperbolicBugma.WirePathTopology HyperbolicBugma.WireEdgeTopology HyperbolicBugma.StripCrossingView
open HyperbolicBugma.PackedLabels HyperbolicBugma.StripStockCore HyperbolicBugma.CutArmRay
set_option maxHeartbeats 300000
theorem dir_view {p q:Point} (H:GridEdge p q):
    (dirOf p q=0∧q.1=p.1+1∧q.2=p.2)∨
    (dirOf p q=1∧q.1=p.1∧q.2=p.2+1)∨
    (dirOf p q=2∧p.1=q.1+1∧p.2=q.2)∨
    (dirOf p q=3∧p.1=q.1∧p.2=q.2+1):=by
  rcases H with H|H|H|H
  · exact Or.inl ⟨by simp [dirOf,H.1],H⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [dirOf,H.1,H.2,show ¬q.2=q.2+1 by omega,show ¬q.1=q.1+1+1 by omega],H⟩))
  · exact Or.inr (Or.inl ⟨by simp [dirOf,H.1,H.2,show ¬p.1=p.1+1 by omega],H⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [dirOf,←H.1,show ¬p.1=p.1+1 by omega,show ¬q.2=p.2+1 by omega],H⟩))

theorem dir_neighbor_unique {p q r:Point} (H:GridEdge p q) (H':GridEdge p r)
    (he:dirOf p q=dirOf p r):q=r:=by
  rcases dir_view H with ⟨h,ha,hb⟩|⟨h,ha,hb⟩|⟨h,ha,hb⟩|⟨h,ha,hb⟩ <;>
    rcases dir_view H' with ⟨h',ha',hb'⟩|⟨h',ha',hb'⟩|⟨h',ha',hb'⟩|⟨h',ha',hb'⟩ <;>
    rw [h,h'] at he <;> try contradiction
  all_goals exact Prod.ext (by omega) (by omega)

/-- Pair view of an incident edge oriented from the requested site. -/
def Incident {S:Instance} {w:Nat} {B:Bandwidth S w} (e:OwnedEdge B) (p q:Point):Prop:=
  (e.src=p∧e.dst=q)∨(e.src=q∧e.dst=p)

theorem incident_pair {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} (he:e∈allEdges hS B) (H:Incident e p q):
    ((p,q)∈pairs (wirePath e.wire.val)∨(q,p)∈pairs (wirePath e.wire.val))∧GridEdge p q:=by
  obtain ⟨u,hu,he'⟩:=List.mem_flatMap.mp he
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp he'
  subst e
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Or.inl r.property,pair_route_edge (wire_route u.val) r.property⟩
  · exact ⟨Or.inr r.property,grid_edge_symm (pair_route_edge (wire_route u.val) r.property)⟩

theorem neighbor_wire_owner {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e e':OwnedEdge B} {p q q':Point}
    (he:e∈allEdges hS B) (he':e'∈allEdges hS B) (H:Incident e p q) (H':Incident e' p q')
    (hd:dirOf p q=dirOf p q'):e.wire=e'.wire:=by
  obtain ⟨hp,hg⟩:=incident_pair hS B he H
  obtain ⟨hp',hg'⟩:=incident_pair hS B he' H'
  have heq:=dir_neighbor_unique hg hg' hd
  subst q'
  rcases hp with hp|hp
  · exact pair_distinct_wire hS B hp hp'
  · exact pair_distinct_wire hS B hp (Or.symm hp')

theorem incident_owner_exact {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} (he:e∈allEdges hS B) (H:Incident e p q):
    incidentOwner hS B p (dirOf p q)=some e.wire:=by
  let d:=dirOf p q
  have hg:(incident_pair hS B he H).2=(incident_pair hS B he H).2:=rfl
  unfold incidentOwner
  let pred:=fun a:OwnedEdge B=>decide (a.src=p ∧ dirOf a.src a.dst=d) ||
      decide (a.dst=p ∧ reverseDir (dirOf a.src a.dst)=d)
  change ((allEdges hS B).find? pred).map OwnedEdge.wire=some e.wire
  have hP:pred e=true:=by
    rcases H with ⟨hp,hq⟩|⟨hp,hq⟩
    · simp [pred,d,hp,hq]
    · have hh:=dirOf_reverse e.adjacent
      rw [hp,hq] at hh
      simp [pred,d,hp,hq,hh]
  cases hf:(allEdges hS B).find? pred with
  | none=>have hh:=List.find?_eq_none.mp hf e he;rw [hP] at hh;contradiction
  | some t=>
    have ht:=List.mem_of_find?_eq_some hf
    have hPt:=List.find?_some hf
    have hParts: (t.src=p ∧ dirOf t.src t.dst=d)∨(t.dst=p ∧ reverseDir (dirOf t.src t.dst)=d):=by
      simpa [pred] using hPt
    have hw:e.wire=t.wire:=by
      rcases hParts with ⟨hp,hd⟩|⟨hp,hd⟩
      · exact neighbor_wire_owner hS B (q':=t.dst) he ht H (Or.inl ⟨hp,rfl⟩) (by change d=dirOf p t.dst;rw [←hp,hd])
      · have hrev:=dirOf_reverse t.adjacent
        exact neighbor_wire_owner hS B (q':=t.src) he ht H (Or.inr ⟨rfl,hp⟩) (by change d=dirOf p t.src;rw [←hp,hrev,hd])
    simp [hf,hw]

end HyperbolicBugma.IncidentLabels
