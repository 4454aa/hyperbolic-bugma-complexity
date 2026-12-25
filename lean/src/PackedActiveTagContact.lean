import PackedActiveContactAudit
namespace HyperbolicBugma.PackedActiveTagContact
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedLockRegions HyperbolicBugma.IncidentLabels
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.PackedTemplateBounds HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.PackedOpenClassification HyperbolicBugma.PackedOpenCover HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.WideHaloSeparation HyperbolicBugma.PackedEdgeQuery
open HyperbolicBugma.PackedActiveContactAudit HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone
open HyperbolicBugma.ActualArmTransport HyperbolicBugma.FermiGridSeparation
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
attribute [local irreducible] sites allEdges labelRecords siteTags lockFrames crossFrames

/-- Interior native cut neighbors are either the one inward or one outward
    straight step; exterior prefix may touch active native only at 19→18. -/
def ActiveBoundary (S : GridScale) {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) (u : Vec) (z : Node) (v : Vec) : Prop :=
    ∃ i : Fin 4,sideLabel hI B p (cutSector lock i)=some z ∧
      ((u=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 16).c0 ∧
         (v=(prefixFrame lock i 15).c0∨v=(prefixFrame lock i 17).c0)) ∨
       (u=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 19).c0 ∧
         v=(prefixFrame lock i 18).c0))

theorem edge_active_gap {S : GridScale} (G : GridFamily S) {p q r : Point} (hp:GridEdge p q)
    {lock : Bool} {v : Vec} (hv:queryLocal lock v) {F : Frame} (hf:F∈edgeLocal G p q) :
    ¬originalEdge F.c0 (shift (macroFrame r.1 (S.row r.2)) v) := by
  obtain ⟨u,hu,n,hn,hw⟩:=edgeLocal_near G p q hf
  have hu':=linked_normal G hp hu
  have hg : ¬closeSq (4^5) (shift (macroFrame r.1 (S.row r.2)) v) u := by
    cases hd:edgeHoriz p q
    · simp only [hd,Bool.false_eq_true,if_false] at hu'
      unfold verticalCells at hu'
      rw [HyperbolicBugma.FermiVerticalRoute.vertical_template] at hu'
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu'
      exact vertical_query_clear G (edgeBase p q).1 (edgeBase p q).2 (p:=r) hv ha
    · simp only [hd,if_true] at hu'
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu'
      exact horiz_query_clear (G.horiz (edgeBase p q).2) (i:=(edgeBase p q).1) (p:=r) hv ha
  intro he
  have hV:=(query_box (S:=S) (p:=r) hv).1
  have hh:=walk_reverse (walk_trans hw (Walk.cons he (Walk.nil hV)))
  obtain ⟨hvf,huf,hc⟩:=walk_close hh
  have hpow:∀ k:Fin 6,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^5:=by decide
  exact hg (close_mono hvf huf (hpow ⟨n+1,by omega⟩).1 (hpow ⟨n+1,by omega⟩).2 hc)

theorem device_tag_active_contact {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) {u : Vec} {z : Node} {q : Nat} (hq:activeR19 lock q=true)
    (hu:(u,z)∈cutTags (S:=S) hI B p lock++prefixTags (S:=S) hI B p lock++armTags G hI B p lock)
    (hc:originalEdge u (shift (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[q]!.c0)) :
    ActiveBoundary S hI B p lock u z (sourceFrames lock)[q]!.c0 := by
  obtain ⟨i,F,hF,rfl,hz⟩:=device_tags_source G hI B p lock hu
  have ht:=macro_valid p.1 (S.row p.2)
  have he:=inverse_edge _ ht.1 ht.2.2 hc
  rw [HyperbolicBugma.SweepBound.inverseShift_shift_general _ _ ht.1,
      HyperbolicBugma.SweepBound.inverseShift_shift_general _ _ ht.1] at he
  have hm:=active_center_mem hq
  cases hF with
  | cut k=>
    refine ⟨cutIndex lock k,hz,Or.inl ⟨?_,cut_active_contact hm he⟩⟩
    rw [native_cut_prefix_match]
  | tail i F hF=>
    obtain ⟨h1,h2⟩:=prefix_active_contact hF hm (Or.inr he)
    exact ⟨_,hz,Or.inr ⟨congrArg (shift (macroFrame p.1 (S.row p.2))) h1,h2⟩⟩
  | arm i F hF=>
    exact False.elim ((own_arm_query_no_contact G hFar p.2 lock _ hF (active_query hq)).2 he)

theorem exterior_active_contact {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} {lock : Bool} (hr:siteRole hI B p=roleOf lock)
    {q : Nat} (hq:activeR19 lock q=true) {u : Vec} {z : Node}
    (hu:(u,z)∈labelRecords G hI B)
    (hc:originalEdge u (shift (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[q]!.c0)) :
    ActiveBoundary S hI B p lock u z (sourceFrames lock)[q]!.c0 := by
  have hNative:=query_box (S:=S) (p:=p) (active_query hq)
  have hLocal : ∀ t,(u,z)∈siteTags G hI B t→ActiveBoundary S hI B p lock u z (sourceFrames lock)[q]!.c0:=by
    intro t ht
    by_cases he:t=p
    · subst t
      unfold siteTags at ht
      rw [hr] at ht
      cases lock
      · exact device_tag_active_contact G hFar hI B p false hq ht hc
      · exact device_tag_active_contact G hFar hI B p true hq ht hc
    · exact False.elim ((distinct_box_no_contact he (site_tag_box G hI B t ht) hNative).2 hc)
  unfold labelRecords at hu
  simp only [List.mem_append] at hu
  rcases hu with (hu|hu)|hu
  · obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp hu
    apply hLocal t
    unfold siteTags
    split at ht
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
    · simp at ht
  · obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp hu
    exact hLocal t ht
  · obtain ⟨e,_,he⟩:=List.mem_flatMap.mp hu
    obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem he
    rw [←hEq] at hc
    exact False.elim (edge_active_gap G e.adjacent (r:=p) (active_query hq) hF hc)

end HyperbolicBugma.PackedActiveTagContact
