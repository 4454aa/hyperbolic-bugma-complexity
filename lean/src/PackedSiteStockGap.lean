import PackedArmStockGap
namespace HyperbolicBugma.PackedSiteStockGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.StrongOriginGuard HyperbolicBugma.PackedArmStockGap
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldMetric HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedSmallRegion HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.PackedPrefixSeparation
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
set_option maxRecDepth 1024
set_option maxHeartbeats 50000
attribute [local irreducible] stockFrames siteTags cutTags armTags prefixTags plainTags labelRecords

theorem stock_box {S : GridScale} {p : Point} {F : Frame} (hf:F∈stockFrames) :
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) F.c0) := by
  have hh:=stock_small hf
  exact small_box ⟨hh.1,close_mono unitK_future hh.1 (by decide) (by decide : (2:Int)^69≤2^77) hh.2⟩

theorem cut_no_walk {S : GridScale} (p : Point) (i : Fin 4) {F : Frame} (hf:F∈stockFrames)
    {n : Nat} (hn:n≤3) :
    ¬Walk (shift (macroFrame p.1 (S.row p.2)) (cutLocal true i).c0) (shift (macroFrame p.1 (S.row p.2)) F.c0) n := by
  apply no_walk_transport _ (macro_valid p.1 (S.row p.2)).1 (macro_valid p.1 (S.row p.2)).2.2
  intro hw
  obtain ⟨ha,hb,hc⟩:=walk_close hw
  have hpow : ∀ k:Fin 4,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^3:=by decide
  exact cut_stock_gap i hf (close_mono ha hb (hpow ⟨n,by omega⟩).1 (hpow ⟨n,by omega⟩).2 hc)

theorem tagged_site_stock_no_walk {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p q : Point} (hq:siteRole hI B q=.lock) {v : Vec} {a : Node}
    (hv:(v,a)∈siteTags G hI B p) {F : Frame} (hf:F∈stockFrames) {n : Nat} (hn:n≤3) :
    ¬Walk v (shift (macroFrame q.1 (S.row q.2)) F.c0) n := by
  by_cases he:p=q
  · subst q
    unfold siteTags at hv
    rw [hq] at hv
    simp only [List.mem_append] at hv
    rcases hv with (ht|ht)|ht
    · unfold cutTags at ht
      obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ht
      obtain ⟨_,D,hD,he⟩:=tagFrames_mem hi
      simp only [List.mem_singleton] at hD
      subst D
      rw [←he]
      exact cut_no_walk p i hf hn
    · unfold prefixTags at ht
      obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ht
      obtain ⟨_,D,hD,he⟩:=tagFrames_mem hi
      have hD':D∈(allPrefixFrames true i).drop 16:=by
        have hx:((allPrefixFrames true i).drop 16).drop 3=(allPrefixFrames true i).drop 19:=by rw [List.drop_drop]
        rw [←hx] at hD
        exact List.mem_of_mem_drop hD
      rw [←he]
      exact same_site_prefix_stock_no_walk p hD' hf hn
    · unfold armTags at ht
      obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ht
      obtain ⟨_,D,hD,he⟩:=tagFrames_mem hi
      rw [←he]
      exact same_site_arm_stock_no_walk G hFar p i hD hf hn
  · have hg:=box_pair_clear (point_ne_coords he) (site_tag_box G hI B p hv) (stock_box (S:=S) (p:=q) hf)
    exact no_short_walk hg (by omega)

end HyperbolicBugma.PackedSiteStockGap
