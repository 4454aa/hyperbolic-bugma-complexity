import PackedWideOrientationClear
namespace HyperbolicBugma.PackedSiteOrientation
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
open HyperbolicBugma.PackedWideOrientationClear
open HyperbolicBugma.PackedTemplateBounds
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas labelRecords sites allEdges lockFamily

theorem blank_orientation_clear {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) (hng:P≠socketSite B .goal) (hr:siteRole hI B P=.plain)
    {i:Fin 4} (hi:i∈activeSides hI B P)
    {x:Vec} (hx:x∈emptySpoke (G.horiz P.2) i)
    {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory) {p e eh v vh:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) x)=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    ∀ q,InBallTwo (packedAtlas G hI B) p q→∀ j,InBall (packedAtlas G hI B) q j→
      Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v j :=by
  have hV:Future x∧dot x x=Phi.one:=⟨(empty_spoke_cell (G.horiz P.2) i hx).1,(empty_spoke_cell (G.horiz P.2) i hx).2.1⟩
  have Hlocal:∀ F∈widen (emptySpoke (G.horiz P.2) i),F∈armLocal G P .plain (activeSides hI B P):=by
    intro F hF
    change F∈widen ((activeSides hI B P).flatMap (emptySpoke (G.horiz P.2)))
    rw [widen_flatMap]
    exact List.mem_flatMap.mpr ⟨i,hi,hF⟩
  have Htag:=fun F hF=>local_blank_tag G hI B hP hr (Hlocal F hF)
  have Hlocal':∀ F∈widen (emptySpoke (G.horiz P.2) i),F∈armLocal G P (siteRole hI B P) (activeSides hI B P):=by rw [hr];exact Hlocal
  exact @site_orientation_clear S G hFar I w hI B P hP hng _ x hx hV Hlocal' Htag stocks Hw p e eh v vh hp he hv

theorem arm_orientation_clear {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) (hng:P≠socketSite B .goal) {lock:Bool} (hr:siteRole hI B P=roleOf lock)
    (i:Fin 4) {x:Vec} (hx:x∈(G.device P.2 lock).arms i)
    {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory) {p e eh v vh:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) x)=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    ∀ q,InBallTwo (packedAtlas G hI B) p q→∀ j,InBall (packedAtlas G hI B) q j→
      Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v j :=by
  have hV:Future x∧dot x x=Phi.one:=⟨((G.device P.2 lock).armBound i x hx).1,((G.device P.2 lock).armBound i x hx).2.1⟩
  have Hlocal:∀ F∈widen ((G.device P.2 lock).arms i),F∈armLocal G P (roleOf lock) (activeSides hI B P):=by
    intro F hF;rw [arm_role,widen_flatMap]
    exact List.mem_flatMap.mpr ⟨i,(show ∀ i:Fin 4,i∈List.finRange 4 from by decide) i,hF⟩
  have Htag:=fun F hF=>local_arm_tag G hI B hP hr (Hlocal F hF)
  have Hlocal':∀ F∈widen ((G.device P.2 lock).arms i),F∈armLocal G P (siteRole hI B P) (activeSides hI B P):=by rw [hr];exact Hlocal
  exact @site_orientation_clear S G hFar I w hI B P hP hng _ x hx hV Hlocal' Htag stocks Hw p e eh v vh hp he hv

end HyperbolicBugma.PackedSiteOrientation
