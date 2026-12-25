import PackedSiteRouteGap
import IndexedHaloMembership
import WideOrientationLift
namespace HyperbolicBugma.PackedWideOrientationClear
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.PackedWideAt HyperbolicBugma.PackedOpenCover HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout HyperbolicBugma.PackedLabels
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ActualIndexedWideRoute HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.LockedInventory HyperbolicBugma.StripStockCore HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.TaggedVacant HyperbolicBugma.PriorityAtlas HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.MetricDiscretization HyperbolicBugma.LongLock
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.LorentzCone HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.SampleMargins HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedSiteRouteGap HyperbolicBugma.IndexedHaloMembership HyperbolicBugma.WideOrientationLift
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedSiteBox HyperbolicBugma.FermiGridSeparation
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges

theorem ball_two_subset_checked : ball2.all (fun F=>(ball3.map Frame.c0).contains F.c0)=true:=by native_decide

theorem in_ball_two_three {fs:Array Frame} {p q:Nat} (H:InBallTwo fs p q):InBall fs p q:=by
  obtain ⟨hq,F,hF,hc⟩:=H
  obtain ⟨K,hK,hEq⟩:=List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp ball_two_subset_checked F hF))
  exact ⟨hq,K,hK,by rw [hEq];exact hc⟩

theorem center_index_of_bound {fs:Array Frame} (hn:(fs.toList.map Frame.c0).Nodup)
    {q:Nat} (hq:q<fs.size):(fromFrames fs).index.get? fs[q]!.c0=some q:=by
  have hm:fs[q]!∈fs.toList:=by rw [getElem!_pos fs q hq];exact Array.mem_toList.mpr (Array.getElem_mem hq)
  obtain ⟨r,hr⟩:=center_index_exists (List.mem_map.mpr ⟨fs[q]!,hm,rfl⟩)
  have he:r=q:=array_center_inj hn (indexed_center hr).1 hq (indexed_center hr).2.1
  subst r;exact hr

theorem site_orientation_clear {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) (hng:P≠socketSite B .goal)
    {xs:List Vec} {x:Vec} (hx:x∈xs) (hV:Future x∧dot x x=Phi.one)
    (Hlocal:∀ F∈widen xs,F∈armLocal G P (siteRole hI B P) (activeSides hI B P))
    (Htag:∀ F∈widen xs,∃ z,(shift (macroFrame P.1 (S.row P.2)) F.c0,z)∈labelRecords G hI B)
    {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory) {p e eh v vh:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) x)=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    ∀ q,InBallTwo (packedAtlas G hI B) p q→∀ j,InBall (packedAtlas G hI B) q j→
      Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v j :=by
  let fs:=packedAtlas G hI B
  let T:=macroFrame P.1 (S.row P.2)
  have hT:=macro_valid P.1 (S.row P.2)
  have hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hpF:=packed_frame_valid G hI B (indexed_center hp).2.2
  intro q hq j hj
  have hq3:=in_ball_two_three hq
  obtain ⟨D,hD,hDc⟩:=widened_ball_member hx hV hT hpF (indexed_center hp).2.1 hq3
  obtain ⟨F,hF,rfl⟩:=List.mem_map.mp hD
  have heq:shift T F.c0=fs[q]!.c0:=hDc
  have hqidx:=center_index_of_bound hn hq.1
  obtain ⟨z,hz⟩:=Htag F hF
  rw [heq] at hz
  obtain ⟨n,hnode⟩:=tag_node_exists G hI B hqidx ⟨z,hz⟩
  obtain ⟨hf,hb⟩:=armLocal_bound G P _ _ (Hlocal F hF)
  have hbox:BoxTube S P.1 P.2 fs[q]!.c0:=by rw [←heq];exact install_box hf hb
  obtain ⟨hE,hV'⟩:=site_box_goal_ball G hI B hng hbox hqidx he hv hj
  exact tagged_vacant G hFar hI B Hw hnode hj hE hV'

end HyperbolicBugma.PackedWideOrientationClear
