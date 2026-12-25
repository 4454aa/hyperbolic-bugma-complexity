import GridDirectedEdges
import PackedWireList
import StripCrossingView
namespace HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripCrossingView

def packedWires {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) : List (PackedWire B) :=
  (wires hS B).attach.map (fun u=>⟨u.val,wires_valid hS B u.property⟩)

theorem packed_mem {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) (u : PackedWire B) :
    u∈packedWires hS B := by
  have hm:=wires_cover hS B u.property
  let p : {v // v∈wires hS B}:=⟨u.val,hm⟩
  exact List.mem_map.mpr ⟨p,by simp,Subtype.ext rfl⟩

structure OwnedEdge {S : Instance} {w : Nat} (B : Bandwidth S w) where
  wire : PackedWire B
  src : Point
  dst : Point
  adjacent : GridEdge src dst

def ownedEdges {S : Instance} {w : Nat} {B : Bandwidth S w} (u : PackedWire B) : List (OwnedEdge B) :=
  (pairs (wirePath u.val)).attach.map fun p=>
    ⟨u,p.val.1,p.val.2,pair_route_edge (wire_route u.val) p.property⟩

def allEdges {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) : List (OwnedEdge B) :=
  (packedWires hS B).flatMap ownedEdges

def allSites {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) : List Point :=
  ((packedWires hS B).flatMap fun u=>wirePath u.val)

theorem owned_edge_mem {S : Instance} {w : Nat} {B : Bandwidth S w}
    {u : PackedWire B} {e : OwnedEdge B} (he : e∈ownedEdges u) :
    e.wire=u ∧ e.src∈wirePath u.val ∧ e.dst∈wirePath u.val := by
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp he
  exact ⟨rfl,(pair_mem_endpoints p.property).1,(pair_mem_endpoints p.property).2⟩

theorem all_edges_at_sites {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {e : OwnedEdge B} (he : e∈allEdges hS B) : e.src∈allSites hS B ∧ e.dst∈allSites hS B := by
  obtain ⟨u,hu,he⟩:=List.mem_flatMap.mp he
  obtain ⟨_,hf,ht⟩:=owned_edge_mem he
  unfold allSites
  constructor
  ·
    exact List.mem_flatMap.mpr ⟨u,hu,hf⟩
  ·
    exact List.mem_flatMap.mpr ⟨u,hu,ht⟩

def socketSite {S : Instance} {w : Nat} (B : Bandwidth S w) (s : Socket) : Point := center (socketPort B s)

def lockSiteB {S : Instance} {w : Nat} (B : Bandwidth S w) (p : Point) : Bool :=
  (ports S).any fun q=>decide (socketSite B (.device q)=p) &&
    match S.devices[q.block]? with | some (.lock _)=>true | _=>false

def hAt {b : Nat} (w : Wire b) (p : Point) : Bool := decide (p.2=row w ∧ x w.lo≤p.1 ∧ p.1≤x w.hi)
def vAt {b : Nat} (w : Wire b) (p : Point) : Bool := decide ((p.1=x w.lo∨p.1=x w.hi) ∧ 3≤p.2 ∧ p.2≤row w)

def crossSiteB {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) (p : Point) : Bool :=
  (packedWires hS B).any fun u=>
    hAt u.val p && (packedWires hS B).any (fun v=>decide (u.val.lo≠v.val.lo) && vAt v.val p)

theorem crossSiteB_sound {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) {p : Point}
    (h : crossSiteB hS B p=true) : Nonempty (CrossingAt B p) := by
  obtain ⟨u,_,hu⟩:=List.any_eq_true.mp h
  have hparts:=Bool.and_eq_true_iff.mp hu
  obtain ⟨v,_,hv⟩:=List.any_eq_true.mp hparts.2
  have hparts':=Bool.and_eq_true_iff.mp hv
  refine ⟨⟨u,v,?_,(show H u.val p from by simpa [hAt,H] using hparts.1),(show V v.val p from by simpa [vAt,V] using hparts'.2)⟩⟩
  intro he
  have hd:=of_decide_eq_true hparts'.1
  exact hd (congrArg (fun u : PackedWire B=>u.val.lo) he)

theorem lockSite_row {S : Instance} {w : Nat} (B : Bandwidth S w) {p : Point}
    (h : lockSiteB B p=true) : p.2=2 := by
  obtain ⟨q,_,hq⟩:=List.any_eq_true.mp h
  have he:=of_decide_eq_true (Bool.and_eq_true_iff.mp hq).1
  have hp:=congrArg Prod.snd he
  exact hp.symm

theorem lock_cross_disjoint {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) {p : Point}
    (h : lockSiteB B p=true) : crossSiteB hS B p=false := by
  cases he:crossSiteB hS B p
  · rfl
  · obtain ⟨C⟩:=crossSiteB_sound hS B he
    have hp:=lockSite_row B h
    have hh:=(crossing_strict hS C).2.2.1
    omega

inductive SiteRole where
  | lock
  | cross
  | plain
  deriving DecidableEq,Repr

def siteRole {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) (p : Point) : SiteRole :=
  if lockSiteB B p then .lock else if crossSiteB hS B p then .cross else .plain

def incidentB {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) (p : Point) (d : Fin 4) : Bool :=
  (allEdges hS B).any fun e=>
    decide (e.src=p ∧ dirOf e.src e.dst=d) || decide (e.dst=p ∧ reverseDir (dirOf e.src e.dst)=d)

def activeSides {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) (p : Point) : List (Fin 4) :=
  (List.finRange 4).filter (incidentB hS B p)

theorem edge_incidence {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {e : OwnedEdge B} (he : e∈allEdges hS B) :
    dirOf e.src e.dst∈activeSides hS B e.src ∧ reverseDir (dirOf e.src e.dst)∈activeSides hS B e.dst := by
  constructor <;> apply List.mem_filter.mpr <;> constructor
  · exact (show ∀ i : Fin 4, i ∈ List.finRange 4 from by decide) _
  · apply List.any_eq_true.mpr
    exact ⟨e,he,by simp⟩
  · exact (show ∀ i : Fin 4, i ∈ List.finRange 4 from by decide) _
  · apply List.any_eq_true.mpr
    exact ⟨e,he,by simp⟩

end HyperbolicBugma.PackedGridPlan
