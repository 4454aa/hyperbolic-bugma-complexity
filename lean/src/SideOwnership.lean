import IncidentLabels
import PlainSiteLabels
namespace HyperbolicBugma.SideOwnership
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes
open HyperbolicBugma.WirePathTopology HyperbolicBugma.WireEdgeTopology HyperbolicBugma.StripCrossingView
open HyperbolicBugma.PackedLabels HyperbolicBugma.StripStockCore HyperbolicBugma.CutArmRay
open HyperbolicBugma.IncidentLabels HyperbolicBugma.PlainSiteLabels
open HyperbolicBugma.RouteContraction HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.WireOwnedReach

theorem oriented_pair_view {b:Nat} {w:Wire b} {p q:Point}
    (H:(p,q)∈pairs (wirePath w)∨(q,p)∈pairs (wirePath w)):
    (∃ a,End w a∧p∈stem a∧q∈stem a)∨
      (StripLayout.H w p∧StripLayout.H w q)∨(V w p∧V w q∧p.1=q.1):=by
  rcases H with H|H
  · exact pair_wire_view H
  · rcases pair_wire_view H with ⟨a,ha,hq,hp⟩|⟨hq,hp⟩|⟨hq,hp,he⟩
    · exact Or.inl ⟨a,ha,hp,hq⟩
    · exact Or.inr (Or.inl ⟨hp,hq⟩)
    · exact Or.inr (Or.inr ⟨hp,hq,he.symm⟩)

theorem cross_incident_owned {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} (he:e∈allEdges hS B) (H:Incident e p q)
    (Hr:siteRole hS B p=.cross):
    Own e.wire.val (channelNode p (roomSide (dirOf p q))):=by
  have hc:crossSiteB hS B p=true:=by
    unfold siteRole at Hr
    split at Hr
    · contradiction
    · split at Hr
      · assumption
      · contradiction
  obtain ⟨C⟩:=crossSiteB_sound hS B hc
  have hy:= (crossing_strict hS C).2.2.1
  obtain ⟨hp,hg⟩:=incident_pair hS B he H
  rcases oriented_pair_view hp with ⟨a,ha,hp,hq⟩|⟨hp,hq⟩|⟨hp,hq,hx⟩
  · have hb: p.2≤3:=(stem_block_bounds hp).2.2
    omega
  · have hY:p.2=q.2:=hp.1.trans hq.1.symm
    rcases dir_view hg with ⟨hd,_,_⟩|⟨hd,_,h⟩|⟨hd,_,_⟩|⟨hd,_,h⟩
    · simpa [channelNode,roomSide,hd,Own] using hp
    · omega
    · simpa [channelNode,roomSide,hd,Own] using hp
    · omega
  · rcases dir_view hg with ⟨hd,h,_⟩|⟨hd,_,_⟩|⟨hd,h,_⟩|⟨hd,_,_⟩
    · omega
    · simpa [channelNode,roomSide,hd,Own] using hp
    · omega
    · simpa [channelNode,roomSide,hd,Own] using hp

theorem local_stem_direction :
    ∀ a:Fin 4,∀ x:Fin 6,∀ y:Fin 4,
    (x.val,y.val)∈localStem a→GridEdge (2,2) (x.val,y.val)→roomSide (dirOf (2,2) (x.val,y.val))=a:=by decide

theorem stem_center_direction {a:Port} {q:Point} (Hq:q∈stem a) (He:GridEdge (center a) q):
    roomSide (dirOf (center a) q)=a.side:=by
  obtain ⟨r,Hr,he⟩:=List.mem_map.mp Hq
  obtain ⟨rx,ry⟩:=r
  have hB:=stem_bounds a.side (rx,ry) Hr
  let ix:Fin 6:=⟨rx,hB.1⟩
  let iy:Fin 4:=⟨ry,by have :=hB.2;omega⟩
  have hEdge:GridEdge (2,2) (rx,ry):=by
    rw [←he] at He
    unfold GridEdge at He ⊢; unfold center at He
    simp only [Prod.fst,Prod.snd] at He ⊢
    rcases He with H|H|H|H
    · exact Or.inl ⟨by omega,H.2⟩
    · exact Or.inr (Or.inl ⟨by omega,H.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,H.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,H.2⟩))
  have hdir:dirOf (center a) q=dirOf (2,2) (rx,ry):=by
    rw [←he]
    unfold dirOf center
    simp only [Prod.fst,Prod.snd]
    have h1:(6*a.block+rx=6*a.block+2+1)↔rx=2+1:=by omega
    have h2:(6*a.block+2=6*a.block+rx+1)↔2=rx+1:=by omega
    simp [h1,h2]
  rw [hdir]
  exact local_stem_direction a.side ix iy Hr hEdge

theorem socket_incident_owned {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} {s:Socket}
    (he:e∈allEdges hS B) (H:Incident e p q)
    (Hs:socketAt B p (dirOf p q)=some s):
    End e.wire.val (socketPort B s):=by
  obtain ⟨hs,hp,hd⟩:=socketAt_sound hS B Hs
  obtain ⟨hpair,hg⟩:=incident_pair hS B he H
  have hyp:p.2=2:=by rw [←hp];rfl
  rcases oriented_pair_view hpair with ⟨a,ha,hpa,hqa⟩|⟨hp',hq⟩|⟨hp',hq,hx⟩
  · have hb:=stem_block_bounds hpa
    have hc:(socketPort B s).block=a.block:=by
      rw [←hp] at hb
      change 6*a.block≤6*(socketPort B s).block+2∧6*(socketPort B s).block+2<6*a.block+6∧2≤3 at hb
      omega
    have hcenter:p=center a:=by rw [←hp];simp [socketSite,center,hc]
    have hside:roomSide (dirOf p q)=a.side:=by rw [hcenter];exact stem_center_direction hqa (hcenter ▸ hg)
    have hEq:socketPort B s=a:=by
      have he':(socketPort B s).side=a.side:=hd.trans hside
      cases hs':socketPort B s;cases a;simp_all
    rwa [hEq]
  · have hr:4≤row e.wire.val:=(row_bounds _).1
    have hp:=hp'.1
    omega
  · have hp:=hp'.2.1
    omega

theorem side_label_owned {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} {z:Node}
    (he:e∈allEdges hS B) (H:Incident e p q) (Hz:sideLabel hS B p (dirOf p q)=some z):
    Own e.wire.val z:=by
  unfold sideLabel at Hz
  split at Hz
  · have hr:siteRole hS B p=.cross:=by assumption
    obtain rfl:=Option.some.inj Hz
    exact cross_incident_owned hS B he H hr
  · cases hs:socketAt B p (dirOf p q) with
    | none=>
      rw [hs,incident_owner_exact hS B he H] at Hz
      obtain rfl:=Option.some.inj Hz
      exact ⟨Or.inl rfl,by decide,len_positive _⟩
    | some s=>
      rw [hs] at Hz
      obtain rfl:=Option.some.inj Hz
      exact socket_incident_owned hS B he H hs

theorem incident_tag_reach {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {e:OwnedEdge B} {p q:Point} {z:Node}
    (he:e∈allEdges hS B) (H:Incident e p q) (Hz:sideLabel hS B p (dirOf p q)=some z)
    (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨z,st⟩ ⟨wireLabel e.wire,st⟩ ∧
    Reach (PhysicalStep actualLongContract B) ⟨wireLabel e.wire,st⟩ ⟨z,st⟩:=by
  have hz:=side_label_owned hS B he H Hz
  have hw:Own e.wire.val (wireLabel e.wire):=⟨Or.inl rfl,by decide,len_positive _⟩
  exact ⟨physical_wire_reach B e.wire st hz hw,physical_wire_reach B e.wire st hw hz⟩

end HyperbolicBugma.SideOwnership
