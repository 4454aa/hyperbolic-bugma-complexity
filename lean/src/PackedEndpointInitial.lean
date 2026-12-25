import PackedStartOutwardRep
import PackedGoalRayFinish
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Game HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalActualFast
open HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PackedStartPose
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedLabels HyperbolicBugma.LongLock
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.StripStockCore
open HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions
open HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily

/-- All physical endpoint data in one witness, independent of any global
    routing or simulation hypothesis. -/
theorem endpoint_initial {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    let fs:=packedAtlas G hI B
    let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
    let L:=(lockFamily G hFar hI B).layout
    ∃ e v r eh vh rd ed:Nat, ∃ init,
      (fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e ∧
      (fromFrames fs).index.get? (shift T goalSupportFrame.c0)=some v ∧
      (fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some r ∧
      e≠v ∧ eh<4 ∧ vh<4 ∧
      step (fullG fs) e eh=some (v,vh) ∧ step (fullG fs) r rd=some (e,ed) ∧
      (∀ d q td,step (fullG fs) v d=some (q,td)→q=e) ∧
      (∀ st,(∀ i,st i∈inventory)→StockGoal (fullG fs)
          (stationary L Stock.entities st e eh v vh) e eh v vh) ∧
      Rep (fullG fs) L (nodeAt G hI B) e eh v vh init (initialPhysical actualLongContract B) ∧
      ∃ hero heart h ah, fs[hero]!.c0=(chartFrame S (socketSite B .start) terminalFrame).c0 ∧
        fs[heart]!.c0=(chartFrame S (socketSite B .start) attachedFrame).c0 ∧
        Carrier (fullG fs) init hero h heart ah := by
  dsimp only
  let fs:=packedAtlas G hI B
  let t:=socketSite B .goal
  let T:=macroFrame t.1 (S.row t.2)
  have hm:=goal_site_mem hI B
  have hp:=goal_site_plain hI B
  have hi:=goal_active hI B
  obtain ⟨e,v,r,eh,vh,rd,ed,he,hv,hr,hd,hs,hs',ha⟩:=goal_actual G hI B hm hp hi
    (fun i hi=>goal_side_only hI B hi)
  have sem:=full_step_semantics hs
  have eb:BoxTube S t.1 t.2 fs[e]!.c0:=by
    rw [(indexed_center he).2.1]
    exact small_box goalSmall.1
  have vb:BoxTube S t.1 t.2 fs[v]!.c0:=by
    rw [(indexed_center hv).2.1]
    exact small_box goalSmall.2.1
  obtain ⟨init,HI,HR⟩:=start_outward_rep G hFar hI B eb vb
  refine ⟨e,v,r,eh,vh,rd,ed,init,he,hv,hr,hd,sem.2.1,sem.2.2.2.1,hs,hs',ha,?_,HI,HR⟩
  intro st hw
  exact goal_stock G hFar hI B hw he hv hd hs
#print axioms endpoint_initial
end HyperbolicBugma.PackedReduction
