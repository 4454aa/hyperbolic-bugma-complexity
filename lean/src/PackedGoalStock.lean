import PackedPlainBox
import PackedGoalActualFast
import GoalSiteFacts
import ModuleTailFacts
namespace HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.Game HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedLabels
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedGoalLocal HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.PackedStartPose HyperbolicBugma.PackedGoalActualFast
open HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.FermiGridSources
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance

theorem goalSmall :
    (Future goalEnemyFrame.c0 ∧ closeSq (2^77) unitK goalEnemyFrame.c0) ∧
    (Future goalSupportFrame.c0 ∧ closeSq (2^77) unitK goalSupportFrame.c0) ∧
    (Future goalAttackFrame.c0 ∧ closeSq (2^77) unitK goalAttackFrame.c0) := by native_decide

theorem goal_foreign {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) :
    ∀ i,isLock I i→socketSite B .goal≠lockSite B i:=by
  intro i hi he
  have Hlock:siteRole hI B (lockSite B i)=.lock:=lockSite_role hI B hi
  rw [←he,goal_site_plain hI B] at Hlock
  contradiction

theorem goal_index_no_owner {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {q:Nat} {z:Vec} (hz:Future z ∧ closeSq (2^77) unitK z)
    (H:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) z)=some q):
    (lockFamily G hFar hI B).layout.owner q=none := by
  have hh:=indexed_center H
  apply box_no_owner G hFar hI B (p:=socketSite B .goal) _ (goal_foreign hI B)
  rw [hh.2.1]
  exact small_box hz

theorem goal_stock {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh :Nat} {stocks:Nat→HyperbolicBugma.LongLock.Stock}
    (hw:∀ i,stocks i∈HyperbolicBugma.LongLock.inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (hne:e≠v)
    (hstep:step (fullG (packedAtlas G hI B)) e eh=some (v,vh)) :
    StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout HyperbolicBugma.LongLock.Stock.entities stocks e eh v vh) e eh v vh := by
  have E:=indexed_center he
  have V:=indexed_center hv
  have hs:(fullG (packedAtlas G hI B)).rows.size=(packedAtlas G hI B).size:=by rw [full_rows,atlas_row_size]
  apply long_stationary_goal hw (by omega) (by omega) (by omega) hne
    (goal_index_no_owner G hFar hI B goalSmall.1 he)
    (goal_index_no_owner G hFar hI B goalSmall.2.1 hv) hstep

end HyperbolicBugma.PackedGoalStock
