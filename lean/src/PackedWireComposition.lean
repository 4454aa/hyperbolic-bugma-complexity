import PackedReadyPose
import PackedReadyTrivial
import SideOwnership
namespace HyperbolicBugma.PackedWireComposition
open HyperbolicBugma.RouteContraction HyperbolicBugma.MetricDiscretization HyperbolicBugma.Segments
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.GridDirectedEdges HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedWireList HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedLockRegions HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose HyperbolicBugma.StripLayout
set_option maxHeartbeats 150000

/-- Adjacency in one given actual wire's centerline; both orientations are allowed. -/
def WireEdge {I:Instance} {w:Nat} {B:Bandwidth I w} (u:PackedWire B) (p q:Point):Prop:=
  (p,q)∈pairs (wirePath u.val)∨(q,p)∈pairs (wirePath u.val)

theorem wire_edge_symm {I:Instance} {w:Nat} {B:Bandwidth I w} {u:PackedWire B} {p q:Point} (h:WireEdge u p q):WireEdge u q p:=Or.symm h

theorem wire_edge_owned {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {p q:Point}
    (h:WireEdge u p q):∃ e∈allEdges hI B,e.wire=u∧HyperbolicBugma.IncidentLabels.Incident e p q:=by
  rcases h with h|h
  · let e:OwnedEdge B:=⟨u,p,q,pair_route_edge (wire_route u.val) h⟩
    refine ⟨e,List.mem_flatMap.mpr ⟨u,packed_mem hI B u,?_⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
    unfold ownedEdges
    exact List.mem_map.mpr ⟨⟨(p,q),h⟩,by simp,rfl⟩
  · let e:OwnedEdge B:=⟨u,q,p,pair_route_edge (wire_route u.val) h⟩
    refine ⟨e,List.mem_flatMap.mpr ⟨u,packed_mem hI B u,?_⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩
    unfold ownedEdges
    exact List.mem_map.mpr ⟨⟨(q,p),h⟩,by simp,rfl⟩

theorem wire_edge_geom {I:Instance} {w:Nat} {B:Bandwidth I w} {u:PackedWire B} {p q:Point} (h:WireEdge u p q):GridEdge p q:=by
  rcases h with h|h
  · exact pair_route_edge (wire_route u.val) h
  · exact grid_edge_symm (pair_route_edge (wire_route u.val) h)

theorem route_pair_reach {A:Type} {E R:A→A→Prop} {a b:A} {xs:List A} (P:Route E a b xs)
    (H:∀ t∈pairs xs,R t.1 t.2):Reach R a b:=by
  induction P with
  | single p=>exact .refl _
  | @cons p q r xs he P ih=>
    have hhead:∃ ys,xs=q::ys:=by cases P <;> exact ⟨_,rfl⟩
    obtain ⟨ys,rfl⟩:=hhead
    have hfirst:R p q:=H (p,q) (by simp [pairs])
    have htail:∀ t∈pairs (q::ys),R t.1 t.2:=by intro t ht;exact H t (by simp [pairs,ht])
    exact reach_trans (.snoc (.refl _) hfirst) (ih htail)

theorem wire_route_reach {I:Instance} {w:Nat} {B:Bandwidth I w} (u:PackedWire B):
    Reach (WireEdge u) (center u.val.lo) (center u.val.hi):=
  route_pair_reach (wire_route u.val) (fun t ht=>Or.inl ht)

theorem symmetric_reach {A:Type} {E:A→A→Prop} (hs:∀ {p q},E p q→E q p) {p q:A} (H:Reach E p q):Reach E q p:=by
  induction H with
  | refl=>exact .refl _
  | snoc _ h ih=>exact reach_trans (.snoc (.refl _) (hs h)) ih

theorem initial_neighbor {A:Type} {E:A→A→Prop} {p q:A} (H:Reach E p q) (hne:p≠q):∃ r,E p r:=by
  induction H with
  | refl=>contradiction
  | @snoc b c P h ih=>
    by_cases he:p=b
    · exact ⟨c,he.symm ▸ h⟩
    · exact ih he

def PortPose {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬HyperbolicBugma.SampleMargins.closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (e eh v vh:Nat)
    (st:Nat→Stock) (s:State) (p q:Point):Prop:=
  AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh st s (socketCell G p (dirOf p q))

theorem path_along_wire {I:Instance} {w:Nat} {B:Bandwidth I w} {u:PackedWire B}
    {g:Geometry} {P:State→Point→Point→Prop} {a b:Point} {s:State} {a':Point} (H:Reach (WireEdge u) a b)
    (Hstart:P s a a') (ha':WireEdge u a a')
    (Hlocal:∀ t p q r,WireEdge u p q→WireEdge u p r→P t p q→∃ v n,P v p r∧Segments.Path (RawAction g) t v n)
    (Hedge:∀ t p q,WireEdge u p q→P t p q→∃ v n,P v q p∧Segments.Path (RawAction g) t v n):
    ∃ t n b',WireEdge u b b'∧P t b b'∧Segments.Path (RawAction g) s t n:=by
  induction H with
  | refl=>exact ⟨s,0,a',ha',Hstart,.nil _⟩
  | @snoc j b H h ih=>
    obtain ⟨v,n,r,hr,Hv,Hpath⟩:=ih
    obtain ⟨x,k,Hx,Hpath'⟩:=Hlocal v j r b hr h Hv
    obtain ⟨y,l,Hy,Hpath''⟩:=Hedge x j b h Hx
    exact ⟨y,n+k+l,j,wire_edge_symm h,Hy,path_append (path_append Hpath Hpath') Hpath''⟩

end HyperbolicBugma.PackedWireComposition
