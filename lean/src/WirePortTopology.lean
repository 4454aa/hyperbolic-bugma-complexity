import PackedWireComposition
namespace HyperbolicBugma.WirePortTopology
open HyperbolicBugma.RouteContraction HyperbolicBugma.MetricDiscretization HyperbolicBugma.Segments
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.GridDirectedEdges HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.PackedWireComposition
open HyperbolicBugma.SideOwnership HyperbolicBugma.WirePathTopology HyperbolicBugma.WireEdgeTopology
open HyperbolicBugma.PackedLabels HyperbolicBugma.PlainSiteLabels HyperbolicBugma.StripCrossingView
open HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.PackedGapVacant HyperbolicBugma.PackedLockRegions
set_option maxHeartbeats 250000
attribute [local irreducible] packedWires crossSiteB siteRole wirePath

theorem connector_block_distinct {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a b:Socket} (H:Connector I a b):
    (socketPort B a).block≠(socketPort B b).block:=by
  intro he
  obtain ⟨ha,hb⟩:=connector_valid hI H
  obtain ⟨hc,hf⟩:=same_block_descriptor B ha hb he
  cases H with
  | spokeOut p hp=>simp [slotOffset] at hf;omega
  | spokeIn p hp=>simp [slotOffset] at hf
  | mate p q hm=>
    have hs:p.side=q.side:=Fin.ext (by simpa [slotOffset,Nat.add_left_cancel_iff] using hf)
    have hb:p.block=q.block:=hc
    have hne: p≠q:=(hI.matching_valid hm).2.2
    exact hne (by cases p;cases q;simp_all)
  | startOut=>simp [slotOffset] at hf;have :=I.start.side.isLt;omega
  | startIn=>simp [slotOffset] at hf;have :=I.start.side.isLt;omega
  | goalOut=>simp [slotOffset] at hf;have :=I.goal.side.isLt;omega
  | goalIn=>simp [slotOffset] at hf;have :=I.goal.side.isLt;omega

theorem wire_block_distinct {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (u:PackedWire B):
    u.val.lo.block≠u.val.hi.block:=by
  obtain ⟨a,b,hab,ha,hb⟩:=u.property
  rw [ha,hb]
  exact connector_block_distinct hI B hab

theorem endpoint_block_eq {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {a b:Port}
    (ha:End u.val a) (hb:End u.val b) (H:a.block=b.block):a=b:=by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact False.elim (wire_block_distinct hI B u H)
  · exact False.elim (wire_block_distinct hI B u H.symm)
  · rfl

theorem room_edge_side {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {a:Port} {q:Point}
    (ha:End u.val a) (H:WireEdge u (center a) q):roomSide (dirOf (center a) q)=a.side:=by
  have hg:=wire_edge_geom H
  rcases oriented_pair_view H with ⟨b,hb,hp,hq⟩|⟨hp,hq⟩|⟨hp,hq,hx⟩
  · have he:a.block=b.block:=by
      have hh:=stem_block_bounds hp
      change 6*b.block≤6*a.block+2∧6*a.block+2<6*b.block+6∧2≤3 at hh
      omega
    have hab:=endpoint_block_eq hI B ha hb he
    subst b
    exact stem_center_direction hq hg
  · have hb:4≤row u.val:=(row_bounds u.val).1
    have hh:2=row u.val:=hp.1
    omega
  · have hh:3≤2:=hp.2.1
    omega

theorem room_center_end {I:Instance} {w:Nat} {B:Bandwidth I w} {u:PackedWire B} {p q:Point}
    (hy:p.2=2) (hx:p.1%6=2) (H:WireEdge u p q):∃ a,End u.val a∧p=center a:=by
  rcases oriented_pair_view H with ⟨a,ha,hp,hq⟩|⟨hp,hq⟩|⟨hp,hq,he⟩
  · have H:=stem_block_bounds hp
    refine ⟨a,ha,Prod.ext ?_ hy⟩
    change p.1=6*a.block+2
    omega
  · have hh:=hp.1
    have hb:4≤row u.val:=(row_bounds u.val).1
    omega
  · have hh:=hp.2.1
    omega

theorem roomSide_inj : ∀ d e:Fin 4,roomSide d=roomSide e→d=e:=by decide

theorem same_lock_side {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {p q r:Point}
    (hr:siteRole hI B p=.lock) (H:WireEdge u p q) (K:WireEdge u p r):dirOf p q=dirOf p r:=by
  obtain ⟨i,hi,he⟩:=lock_site_exists hI B hr
  have hy:p.2=2:=by rw [he];rfl
  have hx:p.1%6=2:=by rw [he];change (6*(socketPort B (.device ⟨i,0⟩)).block+2)%6=2;omega
  obtain ⟨a,ha,heq⟩:=room_center_end hy hx H
  rw [heq] at H K ⊢
  exact roomSide_inj _ _ ((room_edge_side hI B ha H).trans (room_edge_side hI B ha K).symm)

theorem wire_cross_one_channel {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {p q r:Point}
    (hr:siteRole hI B p=.cross) (H:WireEdge u p q) (K:WireEdge u p r):
    (roomSide (dirOf p q)).val%2=(roomSide (dirOf p r)).val%2:=by
  obtain ⟨e,he,hu,hi⟩:=wire_edge_owned hI B H
  obtain ⟨f,hf,hv,hj⟩:=wire_edge_owned hI B K
  have heo:=cross_incident_owned hI B he hi hr
  have hfo:=cross_incident_owned hI B hf hj hr
  rw [hu] at heo;rw [hv] at hfo
  have hc:crossSiteB hI B p=true:=by
    unfold siteRole at hr
    split at hr
    · contradiction
    · split at hr
      · assumption
      · contradiction
  have hC:Nonempty (CrossingAt B p):=crossSiteB_sound hI B hc
  obtain ⟨C⟩:=hC
  have noBoth:¬(StripLayout.H u.val p∧StripLayout.V u.val p):=by
    intro H
    have hu:C.horizontal=u:=by
      by_cases hh:C.horizontal=u
      · exact hh
      · exact False.elim (horizontal_disjoint (packed_disjoint hI B hh) C.h H.1)
    have hv:C.vertical=u:=by
      by_cases hh:C.vertical=u
      · exact hh
      · exact False.elim (vertical_disjoint (packed_disjoint hI B hh) C.v H.2)
    exact C.different (hu.trans hv.symm)
  by_cases h:(roomSide (dirOf p q)).val%2=0 <;> by_cases h':(roomSide (dirOf p r)).val%2=0
  · rw [h,h']
  · exfalso; exact noBoth ⟨by simpa [channelNode,h',Own] using hfo,by simpa [channelNode,h,Own] using heo⟩
  · exfalso; exact noBoth ⟨by simpa [channelNode,h,Own] using heo,by simpa [channelNode,h',Own] using hfo⟩
  · omega

theorem connector_reach {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {a b:Socket} (H:Connector I a b):
    let u:PackedWire B:=⟨connectorWire hI B H,connectorWire_witness hI B H⟩
    Reach (WireEdge u) (socketSite B a) (socketSite B b):=by
  intro u
  have hh:=wire_route_reach u
  rcases connectorWire_endpoints hI B H with ⟨ha,hb⟩|⟨ha,hb⟩
  · change u.val.lo=socketPort B a at ha
    change u.val.hi=socketPort B b at hb
    rw [ha,hb] at hh
    exact hh
  · change u.val.lo=socketPort B b at ha
    change u.val.hi=socketPort B a at hb
    rw [ha,hb] at hh
    exact symmetric_reach wire_edge_symm hh

end HyperbolicBugma.WirePortTopology
