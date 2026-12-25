import PackedAllTagStockGap
import PackedRegionVacancy
namespace HyperbolicBugma.TaggedVacant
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
set_option maxHeartbeats 500000
attribute [local irreducible] packedAtlas lockFrames lockR19 labelRecords

theorem tagged_vacant {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p q h e eh v vh:Nat} {z:Node} {stocks:Nat→Stock}
    (Hw:∀ i,stocks i∈inventory)
    (H:nodeAt G hI B p h=some z)
    (Hball:InBall (packedAtlas G hI B) p q)
    (Heg:q≠e) (Hvg:q≠v):
    Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v q:=by
  let fs:=packedAtlas G hI B
  let L:Layout:=(lockFamily G hFar hI B).layout
  obtain ⟨hp,Htag⟩:=nodeAt_record G hI B H
  have qBound:q<(fullG fs).rows.size:=by rw [full_rows,atlas_row_size];exact Hball.1
  refine ⟨qBound,Heg,Hvg,?_⟩
  change stationary L Stock.entities stocks e eh v vh q=none
  cases he:L.owner q with
  | none=>simp [stationary,he,goalStock,Heg,Hvg]
  | some r=>
    rcases r with ⟨i,j⟩
    have Hown:=L.owner_sound he
    have Hreg:lockRegion I i j=true:=Hown.2.1
    have Hidx:lockAddress G hI B i j=q:=Hown.2.2
    obtain ⟨hi,hj⟩:=lock_region_spec.mp Hreg
    have hjB:=lockR19_in hj
    have hlarge:255≤j:=by
      by_cases he:255≤j
      · exact he
      · have hsmall:j<255:=by omega
        have hF:lockFrames[j]!∈stockFrames:=by
          unfold stockFrames
          apply List.mem_of_getElem? (i:=j)
          rw [List.getElem?_take]
          have he:j<255:=hsmall
          rw [if_pos he]
          simp [Array.getElem?_toList,hjB,getElem!_pos lockFrames j hjB]
        have Hquery:lockQ19 lockFrames[j]!.c0:=
          (row_guard_sound lock_row_guard19 hjB hj (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1
        have E:=lock_embed G hFar hI B hi
        obtain ⟨hnb,hframe⟩:=E.frame hjB Hquery
        have hframe':fs[q]!.c0=shift (macroFrame (lockSite B i).1 (S.row (lockSite B i).2)) lockFrames[j]!.c0:=by
          rw [←Hidx]
          exact congrArg Frame.c0 hframe
        have hpF:frameValid fs[p]!:=packed_frame_valid G hI B (by change fs[p]!∈fs.toList;rw [getElem!_pos fs p hp];exact Array.mem_toList.mpr (Array.getElem_mem _))
        obtain ⟨n,hn,hwalk⟩:=ball_walk_index hpF Hball
        rw [hframe'] at hwalk
        exact False.elim (all_tag_stock_no_walk G hFar hI B Htag (lockSite_role hI B hi) hF hn hwalk)
    simp [stationary,he,parked_tail_empty (Hw i) hlarge,normalizedOption];rfl

#print axioms tagged_vacant
end HyperbolicBugma.TaggedVacant
