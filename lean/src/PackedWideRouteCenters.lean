import PackedWideRouteData
namespace HyperbolicBugma.PackedWideRouteCenters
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
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.HubPacking
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges

theorem widen_has_center {xs:List Vec} {x:Vec} (hx:x∈xs) (hV:Future x∧dot x x=Phi.one):
    ∃ F∈widen xs,F.c0=x:=by
  obtain ⟨F,hF,hc⟩:=List.mem_map.mp (halo_center_mem (centerFrame x))
  exact ⟨F,List.mem_flatMap.mpr ⟨x,hx,hF⟩,hc.trans (center_frame_spec hV).2⟩

theorem blank_center_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.plain)
    {i:Fin 4} (hi:i∈activeSides hI B p) {x:Vec} (hx:x∈emptySpoke (G.horiz p.2) i):
    ∃ z,(shift (macroFrame p.1 (S.row p.2)) x,z)∈labelRecords G hI B:=by
  have hv:Future x∧dot x x=Phi.one:=⟨(empty_spoke_cell (G.horiz p.2) i hx).1,(empty_spoke_cell (G.horiz p.2) i hx).2.1⟩
  obtain ⟨F,hF,hc⟩:=widen_has_center (xs:=(activeSides hI B p).flatMap (emptySpoke (G.horiz p.2))) (List.mem_flatMap.mpr ⟨i,hi,hx⟩) hv
  have H:F∈armLocal G p .plain (activeSides hI B p):=hF
  obtain ⟨z,hz⟩:=local_blank_tag G hI B hp hr H
  rw [hc] at hz
  exact ⟨z,hz⟩

theorem blank_route_data {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.plain)
    {i:Fin 4} (hi:i∈activeSides hI B p) {x:Vec}
    (hx:x∈(emptySpoke (G.horiz p.2) i).map (shift (macroFrame p.1 (S.row p.2)))):
    (∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q) ∧
    (∃ z,(x,z)∈labelRecords G hI B) :=by
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  exact ⟨packed_blank_wide G hI B hp hr hi hu,blank_center_tag G hI B hp hr hi hu⟩

theorem arm_center_tag {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} (hp:p∈sites hI B) {lock:Bool} (hr:siteRole hI B p=roleOf lock)
    (i:Fin 4) {x:Vec} (hx:x∈(G.device p.2 lock).arms i):
    ∃ z,(shift (macroFrame p.1 (S.row p.2)) x,z)∈labelRecords G hI B:=by
  have hv:Future x∧dot x x=Phi.one:=⟨((G.device p.2 lock).armBound i x hx).1,((G.device p.2 lock).armBound i x hx).2.1⟩
  obtain ⟨F,hF,hc⟩:=widen_has_center (xs:=(List.finRange 4).flatMap (G.device p.2 lock).arms) (List.mem_flatMap.mpr ⟨i,(show ∀ i:Fin 4,i∈List.finRange 4 from by decide) i,hx⟩) hv
  have H:F∈armLocal G p (roleOf lock) (activeSides hI B p):=by rw [arm_role]; exact hF
  obtain ⟨z,hz⟩:=local_arm_tag G hI B hp hr H
  rw [hc] at hz
  exact ⟨z,hz⟩

theorem arm_route_data {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} (hp:p∈sites hI B) {lock:Bool} (hr:siteRole hI B p=roleOf lock)
    (i:Fin 4) {x:Vec}
    (hx:x∈((G.device p.2 lock).arms i).map (shift (macroFrame p.1 (S.row p.2)))):
    (∃ q<(packedAtlas G hI B).size,(packedAtlas G hI B)[q]!.c0=x∧WideAt (packedAtlas G hI B) q) ∧
    (∃ z,(x,z)∈labelRecords G hI B) :=by
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  exact ⟨packed_arm_wide G hI B hp hr i hu,arm_center_tag G hI B hp hr i hu⟩

end HyperbolicBugma.PackedWideRouteCenters
