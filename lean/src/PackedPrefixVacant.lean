import TaggedVacant
import PackedSiteRouteGap
import GoalSiteFacts
import PackedPrefixPath
namespace HyperbolicBugma.PackedPrefixVacant
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.LongLock
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLabels HyperbolicBugma.PackedAllTagStockGap
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.LockedInventory HyperbolicBugma.ModuleTailFacts HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.LocalGeometry HyperbolicBugma.FermiMacroFrames HyperbolicBugma.AtlasRegionRecords HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedSiteStockGap HyperbolicBugma.PackedArmStockGap HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.WideHaloSeparation HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedSiteRouteGap HyperbolicBugma.PackedGoalLocal HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.PackedPrefixPath HyperbolicBugma.CompleteCutArms HyperbolicBugma.FieldMetric
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
open HyperbolicBugma.ComputedEdges
attribute [local irreducible] packedAtlas lockFrames lockR19 labelRecords

theorem prefix_center_box {S:GridScale} (p:Point) {lock:Bool} (i:Fin 4) {j:Nat}
    (hj:j<(cutPrefix lock i).length):
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j).c0):=by
  have hF:prefixFrame lock i j∈(List.finRange 4).flatMap (allPrefixFrames lock):=
    List.mem_flatMap.mpr ⟨i,(show ∀ i:Fin 4,i∈List.finRange 4 from by decide) i,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  have hc:=prefix_bound (lock:=lock) hF
  have hP:(2^110:Int)≤(2^64)*S.R:=by have :=S.hRT;have :=S.hT;omega
  exact install_box hc.1 (close_mono unitK_future hc.1 (by decide) hP hc.2)

theorem prefix_stock_no_walk {S:GridScale} {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p r:Point} {lock:Bool}
    (hp:siteRole hI B p=roleOf lock) (hr:siteRole hI B r=.lock)
    (i:Fin 4) {j:Nat} (hj:j<(cutPrefix lock i).length) (hmin:16≤j)
    {F:Frame} (hf:F∈stockFrames) {n:Nat} (hn:n≤3):
    ¬Walk (shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i j).c0)
      (shift (macroFrame r.1 (S.row r.2)) F.c0) n:=by
  by_cases he:p=r
  · subst r
    have hl:lock=true:=by
      cases lock with
      | true=>rfl
      | false=>rw [hp] at hr;contradiction
    subst lock
    have hm:prefixFrame true i j∈(allPrefixFrames true i).drop 16:=by
      apply List.mem_of_getElem? (i:=j-16)
      rw [List.getElem?_drop,show 16+(j-16)=j by omega]
      unfold allPrefixFrames
      rw [List.getElem?_map]
      simp [List.getElem?_range,hj]
    exact same_site_prefix_stock_no_walk p hm hf hn
  · have hg:=box_pair_clear (point_ne_coords he) (prefix_center_box (S:=S) p i hj) (stock_box (S:=S) (p:=r) hf)
    exact no_short_walk hg (by omega)

theorem prefix_ball_vacant {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} {lock:Bool} (hr:siteRole hI B P=roleOf lock)
    (i:Fin 4) {j:Nat} (hj:j<(cutPrefix lock i).length) (hmin:16≤j)
    {p q e eh v vh:Nat} {stocks:Nat→Stock}
    (Hw:∀ i,stocks i∈inventory)
    (hp:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i j).c0)=some p)
    (Hball:InBall (packedAtlas G hI B) p q)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v q:=by
  let fs:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  have hng:P≠socketSite B .goal:=by
    intro h;subst P
    have H:=goal_site_plain hI B
    rw [H] at hr;cases lock with | true => exact (show SiteRole.plain ≠ SiteRole.lock from by decide) hr | false=>exact (show SiteRole.plain ≠ SiteRole.cross from by decide) hr
  obtain ⟨Heg,Hvg⟩:=site_box_goal_ball G hI B hng (prefix_center_box (S:=S) P i hj) hp he hv Hball
  have qBound:q<(fullG fs).rows.size:=by rw [full_rows,atlas_row_size];exact Hball.1
  refine ⟨qBound,Heg,Hvg,?_⟩
  change stationary L Stock.entities stocks e eh v vh q=none
  cases ho:L.owner q with
  | none=>simp [stationary,ho,goalStock,Heg,Hvg]
  | some r=>
    rcases r with ⟨k,j'⟩
    have Hown:=L.owner_sound ho
    have Hreg:lockRegion I k j'=true:=Hown.2.1
    have Hidx:lockAddress G hI B k j'=q:=Hown.2.2
    obtain ⟨hk,hj'⟩:=lock_region_spec.mp Hreg
    have hjB:=lockR19_in hj'
    have hlarge:255≤j':=by
      by_cases h:255≤j'
      · exact h
      · have hsmall:j'<255:=by omega
        have hF:lockFrames[j']!∈stockFrames:=by
          unfold stockFrames
          apply List.mem_of_getElem? (i:=j')
          rw [List.getElem?_take]
          rw [if_pos hsmall]
          simp [Array.getElem?_toList,hjB,getElem!_pos lockFrames j' hjB]
        have Hquery:lockQ19 lockFrames[j']!.c0:=
          (row_guard_sound lock_row_guard19 hjB hj' (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1
        have E:=lock_embed G hFar hI B hk
        obtain ⟨hnb,hframe⟩:=E.frame hjB Hquery
        have hframe':fs[q]!.c0=shift (macroFrame (lockSite B k).1 (S.row (lockSite B k).2)) lockFrames[j']!.c0:=by
          rw [←Hidx];exact congrArg Frame.c0 hframe
        have hpF:=packed_frame_valid G hI B (indexed_center hp).2.2
        obtain ⟨n,hn,hwalk⟩:=ball_walk_index hpF Hball
        rw [(indexed_center hp).2.1,hframe'] at hwalk
        exact False.elim (prefix_stock_no_walk hI B hr (lockSite_role hI B hk) i hj hmin hF hn hwalk)
    simp [stationary,ho,parked_tail_empty (Hw k) hlarge,normalizedOption];rfl

end HyperbolicBugma.PackedPrefixVacant
