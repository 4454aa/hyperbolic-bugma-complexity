import PackedAllTagStockGap
import PackedGoalLookup
import PackedGoalStock
namespace HyperbolicBugma.PackedGoalGap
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


open HyperbolicBugma.PackedGoalLabel HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripStockCore
attribute [local irreducible] siteRole socketSite
theorem tagged_edge_goal_no_walk {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    {B : Bandwidth I w} {e : OwnedEdge B} {p : Point} {u : Vec} {a : Node}
    (hu:(u,a)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire)))
    {x : Vec} (hf:Future x∧closeSq (2^77) unitK x) {n : Nat} (hn:n≤3) :
    ¬Walk u (shift (macroFrame p.1 (S.row p.2)) x) n := by
  obtain ⟨_,D,hD,he⟩:=tagFrames_mem hu
  rw [←he]
  obtain ⟨v,hv,m,hm,hw⟩:=edgeLocal_near G e.src e.dst hD
  intro hc
  have hh:=walk_trans hw hc
  have hStock:=hf
  have hNear:=close_mono unitK_future hStock.1 (by decide) (by have :=S.hRT; have :=S.hT; omega : (2:Int)^77≤768*S.R) hStock.2
  by_cases hp:p=e.src
  · subst p
    exact no_short_walk (wrong_link_gap G e.adjacent hv (Or.inl ⟨hStock.1,hNear⟩)) (by omega) hh
  · by_cases hq:p=e.dst
    · subst p
      have hD':D∈edgeLocal G e.dst e.src:=by rw [edgeLocal_reverse G (grid_edge_symm e.adjacent)]; exact hD
      obtain ⟨v',hv',m',hm',hw'⟩:=edgeLocal_near G e.dst e.src hD'
      exact no_short_walk (wrong_link_gap G (grid_edge_symm e.adjacent) hv' (Or.inl ⟨hStock.1,hNear⟩)) (by omega) (walk_trans hw' hc)
    · exact no_short_walk (edge_nonincident_box_gap G e.adjacent ⟨hp,hq⟩ hv (small_box (S:=S) (p:=p) hf)) (by omega) hh


theorem tagged_site_goal_no_walk {S : GridScale} (G : GridFamily S)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} {u : Vec} {z : Node} (hu:(u,z)∈siteTags G hI B p)
    (hz:z≠loc B .goal) {x:Vec} (hx:Future x∧closeSq (2^77) unitK x) {n:Nat} (hn:n≤3) :
    ¬Walk u (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x) n := by
  by_cases hp:p=socketSite B .goal
  · subst p
    unfold siteTags at hu
    rw [goal_site_plain hI B] at hu
    exact False.elim (hz (goal_plain_tags_all G hI B hu))
  · have hgap:=box_pair_clear (point_ne_coords hp) (site_tag_box G hI B p hu)
      (small_box (S:=S) (p:=socketSite B .goal) hx)
    exact no_short_walk hgap (by omega)

theorem all_tag_goal_no_walk {S : GridScale} (G : GridFamily S)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {u : Vec} {z : Node} (hu:(u,z)∈labelRecords G hI B) (hz:z≠loc B .goal)
    {x:Vec} (hx:Future x∧closeSq (2^77) unitK x) {n : Nat} (hn:n≤3) :
    ¬Walk u (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x) n := by
  unfold labelRecords at hu
  simp only [List.mem_append] at hu
  rcases hu with (hu|hu)|hu
  · obtain ⟨q,hq,H⟩:=List.mem_flatMap.mp hu
    have H' : (u,z)∈siteTags G hI B q := by
      unfold siteTags
      split at H
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl H)))
      · exact False.elim (List.not_mem_nil H)
    exact tagged_site_goal_no_walk G hI B H' hz hx hn
  · obtain ⟨q,hq,H⟩:=List.mem_flatMap.mp hu
    exact tagged_site_goal_no_walk G hI B H hz hx hn
  · obtain ⟨e,he,H⟩:=List.mem_flatMap.mp hu
    exact tagged_edge_goal_no_walk G (e:=e) (p:=socketSite B .goal) H hx hn


open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.PackedAtlasValidity
attribute [local irreducible] packedAtlas
set_option maxHeartbeats 300000
theorem non_goal_ball {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p h q e v:Nat} {z:Node}
    (H:nodeAt G hI B p h=some z) (hz:z≠loc B .goal)
    (HB:InBall (packedAtlas G hI B) p q)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    q≠e ∧ q≠v := by
  let fs:=packedAtlas G hI B
  obtain ⟨hp,ht⟩:=nodeAt_record G hI B H
  have hf:frameValid fs[p]!:=packed_frame_valid G hI B (by
    rw [getElem!_pos fs p hp];exact Array.mem_toList.mpr (Array.getElem_mem hp))
  obtain ⟨n,hn,hw⟩:=ball_walk_index hf HB
  constructor
  · intro hh
    subst q
    rw [(indexed_center he).2.1] at hw
    exact all_tag_goal_no_walk G hI B ht hz goalSmall.1 hn hw
  · intro hh
    subst q
    rw [(indexed_center hv).2.1] at hw
    exact all_tag_goal_no_walk G hI B ht hz goalSmall.2.1 hn hw

end HyperbolicBugma.PackedGoalGap
