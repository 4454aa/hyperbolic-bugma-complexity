import PackedEdgeStockGap
namespace HyperbolicBugma.PackedAllTagStockGap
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
open HyperbolicBugma.PackedSiteStockGap HyperbolicBugma.PackedEdgeStockGap
set_option maxHeartbeats 50000
set_option maxRecDepth 1024
attribute [local irreducible] stockFrames siteTags labelRecords sites allEdges tagFrames edgeLocal sideLabel

theorem all_tag_stock_no_walk {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {u : Vec} {z : Node} (hu:(u,z)∈labelRecords G hI B) {p : Point} (hp:siteRole hI B p=.lock)
    {F : Frame} (hf:F∈stockFrames) {n : Nat} (hn:n≤3) :
    ¬Walk u (shift (macroFrame p.1 (S.row p.2)) F.c0) n := by
  unfold labelRecords at hu
  simp only [List.mem_append] at hu
  rcases hu with (hu|hu)|hu
  · obtain ⟨q,hq,H⟩:=List.mem_flatMap.mp hu
    have H' : (u,z)∈siteTags G hI B q := by
      unfold siteTags
      split at H
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
      · simp at H
    exact HyperbolicBugma.PackedSiteStockGap.tagged_site_stock_no_walk G hFar hI B (p:=q) (q:=p) hp H' hf hn
  · obtain ⟨q,hq,H⟩:=List.mem_flatMap.mp hu
    exact HyperbolicBugma.PackedSiteStockGap.tagged_site_stock_no_walk G hFar hI B (p:=q) (q:=p) hp H hf hn
  · obtain ⟨e,he,H⟩:=List.mem_flatMap.mp hu
    exact HyperbolicBugma.PackedEdgeStockGap.tagged_edge_stock_no_walk G (e:=e) (p:=p) H hf hn

end HyperbolicBugma.PackedAllTagStockGap
