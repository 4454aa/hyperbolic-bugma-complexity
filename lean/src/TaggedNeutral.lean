import PlainNeutralLabels
import PackedDeviceTagSide
import PackedTagGeometry
import PackedSameSiteGap
namespace HyperbolicBugma.TaggedNeutral
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedLabels HyperbolicBugma.StripStockCore HyperbolicBugma.CutArmRay
open HyperbolicBugma.IncidentLabels HyperbolicBugma.SideOwnership HyperbolicBugma.PlainNeutralLabels
open HyperbolicBugma.RouteContraction HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.SampleMargins
set_option maxHeartbeats 400000
attribute [local irreducible] labelRecords sites allEdges siteTags tagFrames edgeLocal sideLabel

theorem plain_tag_side {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {u:Vec} {z:Node} (hr:siteRole hI B p=.plain)
    (H:(u,z)∈siteTags G hI B p):∃ d,sideLabel hI B p d=some z:=by
  unfold siteTags at H
  rw [hr] at H
  unfold plainTags at H
  rcases List.mem_append.mp H with H|H
  · obtain ⟨d,_,Hd⟩:=List.mem_flatMap.mp H
    obtain ⟨he,_,_,_⟩:=tagFrames_mem Hd
    refine ⟨d,?_⟩
    unfold sideLabel
    rw [hr]
    simp only [show SiteRole.plain≠SiteRole.cross by decide,if_false]
    cases hs:socketAt B p d with
    | none=>simp [hs] at he
    | some s=>simpa [hs] using he
  · obtain ⟨d,_,Hd⟩:=List.mem_flatMap.mp H
    obtain ⟨he,_,_,_⟩:=tagFrames_mem Hd
    exact ⟨d,he⟩

theorem same_site_tag_reach {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {u v:Vec} {a b:Node}
    (Hu:(u,a)∈siteTags G hI B p) (Hv:(v,b)∈siteTags G hI B p) (H:Contact u v) (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩:=by
  cases hr:siteRole hI B p with
  | lock=>
    have hh:=device_site_same_tag G hFar hI B p true (by simpa [siteTags,hr] using Hu) (by simpa [siteTags,hr] using Hv) H
    rw [hh]
    exact .refl _
  | cross=>
    have hh:=device_site_same_tag G hFar hI B p false (by simpa [siteTags,hr] using Hu) (by simpa [siteTags,hr] using Hv) H
    rw [hh]
    exact .refl _
  | plain=>
    obtain ⟨d,hd⟩:=plain_tag_side G hI B hr Hu
    obtain ⟨d',hd'⟩:=plain_tag_side G hI B hr Hv
    exact plain_side_reach hI B hr hd hd' st

theorem all_tag_view {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {u:Vec} {z:Node} (H:(u,z)∈labelRecords G hI B):
    (∃ p∈sites hI B,(u,z)∈siteTags G hI B p)∨
    (∃ e∈allEdges hI B,(u,z)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire))):=by
  unfold labelRecords at H
  simp only [List.mem_append] at H
  rcases H with (H|H)|H
  · obtain ⟨p,hp,H⟩:=List.mem_flatMap.mp H
    refine Or.inl ⟨p,hp,?_⟩
    unfold siteTags
    split at H
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
    · simp at H
  · exact Or.inl (List.mem_flatMap.mp H)
  · exact Or.inr (List.mem_flatMap.mp H)

theorem edge_site_reach {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e:OwnedEdge B} {p:Point} {u v:Vec} {a b:Node} (he:e∈allEdges hI B)
    (Hu:(u,a)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire)))
    (Hv:(v,b)∈siteTags G hI B p) (H:Contact u v) (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩∧
    Reach (PhysicalStep actualLongContract B) ⟨b,st⟩ ⟨a,st⟩:=by
  obtain ⟨hl,F,hF,hEq⟩:=tagFrames_mem Hu
  have ha:wireLabel e.wire=a:=Option.some.inj hl
  subst a
  have heq:p=e.src∨p=e.dst:=by
    by_cases hs:p=e.src
    · exact Or.inl hs
    · by_cases hd:p=e.dst
      · exact Or.inr hd
      · exact False.elim (no_contact_neg (edge_site_tags_no_contact G hI B ⟨hs,hd⟩ Hu Hv) H)
  change F.c0=u at hEq
  rw [←hEq] at H
  rcases heq with rfl|rfl
  · have hz:=incident_site_tag_side G hI B e.adjacent hF Hv H
    obtain ⟨h1,h2⟩:=incident_tag_reach hI B he (Or.inl ⟨rfl,rfl⟩) hz st
    exact ⟨h2,h1⟩
  · have hFr:F∈edgeLocal G e.dst e.src:=by rwa [edgeLocal_reverse G e.adjacent] at hF
    have hz:=incident_site_tag_side G hI B (grid_edge_symm e.adjacent) hFr Hv H
    obtain ⟨h1,h2⟩:=incident_tag_reach hI B he (Or.inr ⟨rfl,rfl⟩) hz st
    exact ⟨h2,h1⟩

theorem edge_tag_reach {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e e':OwnedEdge B} {u v:Vec} {a b:Node} (he:e∈allEdges hI B) (he':e'∈allEdges hI B)
    (Hu:(u,a)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire)))
    (Hv:(v,b)∈tagFrames id (edgeLocal G e'.src e'.dst) (some (wireLabel e'.wire)))
    (H:Contact u v) (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩:=by
  obtain ⟨ha,F,hF,hEq⟩:=tagFrames_mem Hu
  obtain ⟨hb,F',hF',hEq'⟩:=tagFrames_mem Hv
  have Hz:wireLabel e.wire=a:=Option.some.inj ha
  have Hz':wireLabel e'.wire=b:=Option.some.inj hb
  subst a; subst b
  change F.c0=u at hEq
  change F'.c0=v at hEq'
  rw [←hEq,←hEq'] at H
  have Hedge:(e.src=e'.src∧e.dst=e'.dst)∨(e.src=e'.dst∧e.dst=e'.src):=by
    by_cases h:(e.src=e'.src∧e.dst=e'.dst)∨(e.src=e'.dst∧e.dst=e'.src)
    · exact h
    · exact False.elim (no_contact_neg (different_edge_halos G e.adjacent e'.adjacent h hF hF') H)
  have Hi:Incident e' e.src e.dst:=by
    rcases Hedge with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr ⟨b.symm,a.symm⟩
  have hw:=neighbor_wire_owner hI B he he' (Or.inl ⟨rfl,rfl⟩) Hi rfl
  rw [hw]
  exact .refl _

theorem tagged_contact_reach {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {u v:Vec} {a b:Node}
    (Hu:(u,a)∈labelRecords G hI B) (Hv:(v,b)∈labelRecords G hI B) (H:Contact u v) (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩:=by
  rcases all_tag_view G hI B Hu with ⟨p,hp,Hup⟩|⟨e,he,Hue⟩ <;>
    rcases all_tag_view G hI B Hv with ⟨q,hq,Hvp⟩|⟨e',he',Hve⟩
  · by_cases he:p=q
    · subst q;exact same_site_tag_reach G hFar hI B Hup Hvp H st
    · exact False.elim (no_contact_neg (different_site_tags_no_contact G hI B he Hup Hvp) H)
  · exact (edge_site_reach G hI B he' Hve Hup (contact_symm H) st).2
  · exact (edge_site_reach G hI B he Hue Hvp H st).1
  · exact edge_tag_reach G hI B he he' Hue Hve H st

#print axioms tagged_contact_reach
end HyperbolicBugma.TaggedNeutral
