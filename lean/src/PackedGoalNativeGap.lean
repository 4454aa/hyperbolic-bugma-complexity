import PackedGoalGap
namespace HyperbolicBugma.PackedGoalNativeGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedCutLabels HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.CutArmRay
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripStockCore HyperbolicBugma.StripLayout
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PackedGoalPresence HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.LorentzCone HyperbolicBugma.FermiGridSources
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas siteRole socketSite

theorem native_no_goal {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {F:Frame} (hF:F∈install S p (nativeLocal (siteRole hI B p)))
    {x:Vec} (hx:Future x∧closeSq (2^77) unitK x):
    F.c0≠shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) x := by
  have hp:p≠socketSite B .goal:=by
    intro h
    subst p
    rw [goal_site_plain hI B] at hF
    exact List.not_mem_nil hF
  exact (distinct_box_no_contact hp (installed_native_box hF)
    (small_box (S:=S) (p:=socketSite B .goal) hx)).1

theorem native_centers_no_goal {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {p:Point} {F:Frame}
    (hF:F∈install S p (nativeLocal (siteRole hI B p)))
    {q e v:Nat} (hq:(packedAtlas G hI B)[q]!.c0=F.c0)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    q≠e∧q≠v:=by
  constructor
  · intro h
    subst q
    exact native_no_goal hI B hF goalSmall.1 (hq.symm.trans (indexed_center he).2.1)
  · intro h
    subst q
    exact native_no_goal hI B hF goalSmall.2.1 (hq.symm.trans (indexed_center hv).2.1)

end HyperbolicBugma.PackedGoalNativeGap
