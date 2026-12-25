import WirePortTopology
import PackedReadyTrivial
namespace HyperbolicBugma.PackedConnectorComposition
open HyperbolicBugma.RouteContraction HyperbolicBugma.MetricDiscretization HyperbolicBugma.Segments
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.GridDirectedEdges HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedWireList HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedLockRegions HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose HyperbolicBugma.StripLayout
open HyperbolicBugma.WirePortTopology HyperbolicBugma.PackedWireComposition HyperbolicBugma.PackedReadyPose
open HyperbolicBugma.EndpointReadyReduction HyperbolicBugma.SampleMargins
open HyperbolicBugma.StripRoutes
set_option maxHeartbeats 150000

theorem connector_site_distinct {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a b:Socket} (H:Connector I a b):
    socketSite B a≠socketSite B b:=by
  intro he
  have hx:=congrArg Prod.fst he
  change 6*(socketPort B a).block+2=6*(socketPort B b).block+2 at hx
  exact connector_block_distinct hI B H (by omega)

theorem connector_transfer {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {e eh v vh:Nat}
    {stocks:Nat→Stock} {a b:Socket} {s:State} (H:Connector I a b)
    (Hready:ready G hFar hI B e eh v vh s a stocks)
    (Hstart:∀ (u:PackedWire B) q,End u.val (socketPort B a)→WireEdge u (socketSite B a) q→
      ∃ t n,PortPose G hFar hI B e eh v vh stocks t (socketSite B a) q ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n)
    (Hfinish:∀ (u:PackedWire B) t q,End u.val (socketPort B b)→WireEdge u (socketSite B b) q→
      PortPose G hFar hI B e eh v vh stocks t (socketSite B b) q→
      ∃ t' n,ready G hFar hI B e eh v vh t' b stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) t t' n)
    (Hlocal:∀ (u:PackedWire B) t p q r,WireEdge u p q→WireEdge u p r→PortPose G hFar hI B e eh v vh stocks t p q→
      ∃ t' n,PortPose G hFar hI B e eh v vh stocks t' p r ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) t t' n)
    (Hedge:∀ (u:PackedWire B) t p q,WireEdge u p q→PortPose G hFar hI B e eh v vh stocks t p q→
      ∃ t' n,PortPose G hFar hI B e eh v vh stocks t' q p ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) t t' n):
    ∃ t n,ready G hFar hI B e eh v vh t b stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
  let u:PackedWire B:=⟨connectorWire hI B H,connectorWire_witness hI B H⟩
  have R:Reach (WireEdge u) (socketSite B a) (socketSite B b):=connector_reach hI B H
  have ha:End u.val (socketPort B a):=by
    rcases connectorWire_endpoints hI B H with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ha.symm
    · exact Or.inr hb.symm
  have hb:End u.val (socketPort B b):=by
    rcases connectorWire_endpoints hI B H with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inr hb.symm
    · exact Or.inl ha.symm
  obtain ⟨q,hq⟩:=initial_neighbor R (connector_site_distinct hI B H)
  obtain ⟨t,n,Ht,Hpath⟩:=Hstart u q ha hq
  obtain ⟨x,m,r,hr,Hx,Hpath'⟩:=path_along_wire R Ht hq (Hlocal u) (Hedge u)
  obtain ⟨y,k,Hy,Hpath''⟩:=Hfinish u x r hb hr Hx
  exact ⟨y,n+m+k,Hy,path_append (path_append Hpath Hpath') Hpath''⟩

end HyperbolicBugma.PackedConnectorComposition
