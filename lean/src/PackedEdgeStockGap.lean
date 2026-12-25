import PackedSiteStockGap
import PackedArmStockGap
namespace HyperbolicBugma.PackedEdgeStockGap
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
open HyperbolicBugma.PackedSameSiteGap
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

theorem tagged_edge_stock_no_walk {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    {B : Bandwidth I w} {e : OwnedEdge B} {p : Point} {u : Vec} {a : Node}
    (hu:(u,a)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire)))
    {F : Frame} (hf:F∈stockFrames) {n : Nat} (hn:n≤3) :
    ¬Walk u (shift (macroFrame p.1 (S.row p.2)) F.c0) n := by
  obtain ⟨_,D,hD,he⟩:=tagFrames_mem hu
  rw [←he]
  obtain ⟨v,hv,m,hm,hw⟩:=edgeLocal_near G e.src e.dst hD
  intro hc
  have hh:=walk_trans hw hc
  have hStock:=stock_small hf
  have hNear:=close_mono unitK_future hStock.1 (by decide) (by have :=S.hRT; have :=S.hT; omega : (2:Int)^69≤768*S.R) hStock.2
  by_cases hp:p=e.src
  · subst p
    exact no_short_walk (wrong_link_gap G e.adjacent hv (Or.inl ⟨hStock.1,hNear⟩)) (by omega) hh
  · by_cases hq:p=e.dst
    · subst p
      have hD':D∈edgeLocal G e.dst e.src:=by rw [edgeLocal_reverse G (grid_edge_symm e.adjacent)]; exact hD
      obtain ⟨v',hv',m',hm',hw'⟩:=edgeLocal_near G e.dst e.src hD'
      exact no_short_walk (wrong_link_gap G (grid_edge_symm e.adjacent) hv' (Or.inl ⟨hStock.1,hNear⟩)) (by omega) (walk_trans hw' hc)
    · exact no_short_walk (edge_nonincident_box_gap G e.adjacent ⟨hp,hq⟩ hv (stock_box (S:=S) (p:=p) hf)) (by omega) hh

end HyperbolicBugma.PackedEdgeStockGap
