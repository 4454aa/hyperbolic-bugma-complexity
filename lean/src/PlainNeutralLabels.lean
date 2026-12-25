import SideOwnership
namespace HyperbolicBugma.PlainNeutralLabels
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes
open HyperbolicBugma.WirePathTopology HyperbolicBugma.WireEdgeTopology HyperbolicBugma.StripCrossingView
open HyperbolicBugma.PackedLabels HyperbolicBugma.StripStockCore HyperbolicBugma.CutArmRay
open HyperbolicBugma.IncidentLabels HyperbolicBugma.PlainSiteLabels HyperbolicBugma.SideOwnership
open HyperbolicBugma.RouteContraction HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.WireOwnedReach
set_option maxHeartbeats 300000
theorem endpoint_socket {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {u:PackedWire B} {a:Port} (H:End u.val a):∃ s:Socket,s.valid S∧socketPort B s=a:=by
  obtain ⟨x,y,Hc,hx,hy⟩:=u.property
  obtain ⟨hX,hY⟩:=connector_valid hS Hc
  rcases H with rfl|rfl
  · exact ⟨x,hX,hx.symm⟩
  · exact ⟨y,hY,hy.symm⟩

theorem wire_center_socket {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} {s:Socket} (hs:s.valid S) (hsite:socketSite B s=p)
    (he:e∈allEdges hS B) (Hi:Incident e p q):
    ∃ a:Socket,a.valid S∧socketSite B a=p∧localSide a=roomSide (dirOf p q):=by
  obtain ⟨hp,hg⟩:=incident_pair hS B he Hi
  have hyp:p.2=2:=by rw [←hsite];rfl
  rcases oriented_pair_view hp with ⟨a,ha,hpa,hqa⟩|⟨hp',hq⟩|⟨hp',hq,hx⟩
  · have hb:=stem_block_bounds hpa
    have hc:(socketPort B s).block=a.block:=by
      rw [←hsite] at hb
      change 6*a.block≤6*(socketPort B s).block+2∧6*(socketPort B s).block+2<6*a.block+6∧2≤3 at hb
      omega
    have hcenter:p=center a:=by rw [←hsite];simp [socketSite,center,hc]
    have hside:roomSide (dirOf p q)=a.side:=by rw [hcenter];exact stem_center_direction hqa (hcenter ▸ hg)
    obtain ⟨x,hx,hxA⟩:=endpoint_socket hS B ha
    exact ⟨x,hx,by change center (socketPort B x)=p;rw [hxA,←hcenter],(congrArg Port.side hxA).trans hside.symm⟩
  · have hr:4≤row e.wire.val:=(row_bounds _).1
    have h:=hp'.1;omega
  · have h:=hp'.2.1;omega

theorem incident_owner_view {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} {d:Fin 4} {u:PackedWire B} (H:incidentOwner hS B p d=some u):
    ∃ e∈allEdges hS B,∃ q,Incident e p q∧dirOf p q=d∧e.wire=u:=by
  unfold incidentOwner at H
  let pred:=fun a:OwnedEdge B=>decide (a.src=p ∧ dirOf a.src a.dst=d) ||
      decide (a.dst=p ∧ reverseDir (dirOf a.src a.dst)=d)
  change ((allEdges hS B).find? pred).map OwnedEdge.wire=some u at H
  cases he:(allEdges hS B).find? pred with
  | none=>simp [he] at H
  | some e=>
    have hm:=List.mem_of_find?_eq_some he
    have hp:=List.find?_some he
    have hr: (e.src=p ∧ dirOf e.src e.dst=d)∨(e.dst=p∧reverseDir (dirOf e.src e.dst)=d):=by simpa [pred] using hp
    have hu:e.wire=u:=Option.some.inj (by simpa [he] using H)
    rcases hr with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨e,hm,e.dst,Or.inl ⟨hs,rfl⟩,by rwa [←hs],hu⟩
    · exact ⟨e,hm,e.src,Or.inr ⟨rfl,hs⟩,by rw [←hs,dirOf_reverse e.adjacent,hd],hu⟩

theorem room_incident_socket {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} {d:Fin 4} {u:PackedWire B} (hu:incidentOwner hS B p d=some u)
    {s:Socket} (hs:s.valid S) (hp:socketSite B s=p):
    ∃ a,socketAt B p d=some a:=by
  obtain ⟨e,he,q,Hi,hd,hw⟩:=incident_owner_view hS B hu
  obtain ⟨a,ha,hp',hd'⟩:=wire_center_socket hS B hs hp he Hi
  have h:=socketAt_complete hS B ha
  rw [hp',hd',hd,(roomSide_inverse d).1] at h
  exact ⟨a,h⟩

theorem plain_side_view {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} {d:Fin 4} {z:Node} (hr:siteRole hS B p=.plain)
    (H:sideLabel hS B p d=some z):
    (∃ s:Socket,s.valid S∧socketSite B s=p∧z=loc B s)∨
    (∃ u:PackedWire B,incidentOwner hS B p d=some u∧z=wireLabel u∧
      ∀ s:Socket,s.valid S→socketSite B s≠p):=by
  unfold sideLabel at H
  simp only [hr,show SiteRole.plain≠SiteRole.cross by decide,if_false] at H
  cases hs:socketAt B p d with
  | some s=>
    obtain ⟨hv,hp,_⟩:=socketAt_sound hS B hs
    rw [hs] at H
    exact Or.inl ⟨s,hv,hp,(Option.some.inj H).symm⟩
  | none=>
    rw [hs] at H
    cases he:incidentOwner hS B p d with
    | none=>simp [he] at H
    | some u=>
      rw [he] at H
      refine Or.inr ⟨u,rfl,(Option.some.inj H).symm,?_⟩
      intro s hvs hps
      obtain ⟨a,ha⟩:=room_incident_socket hS B he hvs hps
      rw [hs] at ha
      contradiction

theorem nonroom_wire_same {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} {d d':Fin 4} {u v:PackedWire B}
    (hu:incidentOwner hS B p d=some u) (hv:incidentOwner hS B p d'=some v)
    (hr:siteRole hS B p=.plain) (hn:∀ s:Socket,s.valid S→socketSite B s≠p):u=v:=by
  obtain ⟨e,he,q,Hi,hd,hw⟩:=incident_owner_view hS B hu
  obtain ⟨e',he',q',Hi',hd',hw'⟩:=incident_owner_view hS B hv
  have member (e:OwnedEdge B) (he:e∈allEdges hS B) (q:Point) (Hi:Incident e p q):p∈wirePath e.wire.val:=by
    rcases (incident_pair hS B he Hi).1 with h|h
    · exact (pair_mem_endpoints h).1
    · exact (pair_mem_endpoints h).2
  by_cases h:u=v
  · exact h
  · have hh:=plain_common_site hS B h (hw ▸ member e he q Hi) (hw' ▸ member e' he' q' Hi') hr
    obtain ⟨a,b,ha,hb,hblock,heq,_⟩:=hh
    obtain ⟨s,hs,hS'⟩:=endpoint_socket hS B ha
    exact False.elim (hn s hs ((congrArg center hS').trans heq.symm))

theorem plain_side_reach {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} {d d':Fin 4} {z z':Node} (hr:siteRole hS B p=.plain)
    (H:sideLabel hS B p d=some z) (H':sideLabel hS B p d'=some z') (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨z,st⟩ ⟨z',st⟩:=by
  rcases plain_side_view hS B hr H with ⟨s,hs,hp,rfl⟩|⟨u,hu,rfl,hn⟩ <;>
    rcases plain_side_view hS B hr H' with ⟨s',hs',hp',rfl⟩|⟨v,hv,rfl,hn'⟩
  · have hl:lockSiteB B p=false:=by unfold siteRole at hr;split at hr <;> simp_all
    exact plain_site_reach B hs hs' (hp.trans hp'.symm) (hp.symm ▸ hl) st
  · exact False.elim (hn' s hs hp)
  · exact False.elim (hn s' hs' hp')
  · have he:=nonroom_wire_same hS B hu hv hr hn
    subst v
    exact .refl _

end HyperbolicBugma.PlainNeutralLabels
