import PackedGoalFarRay
import PackedGoalGap
namespace HyperbolicBugma.PackedGoalFarGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiGridSources HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedSmallRegion HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedGoalFarRay
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiAllCardinals HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FermiLocalExtension
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.PackedGoalStock HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance

theorem small_goal_radius :
    closeSq (2^8) unitK goalEnemyFrame.c0 ∧ closeSq (2^8) unitK goalSupportFrame.c0 ∧
    ¬closeSq (2^21) unitK (eastCenter 16) := by native_decide

theorem far_ray_goal_gap {m:Nat} (hm:16≤m) {x:Vec}
    (hx:Future x) (hc:closeSq (2^8) unitK x):
    ¬closeSq (4^6) (shift (cardFrame 1) (eastCenter m)) x := by
  intro H
  have hf:=card_frame_valid 1
  have hV:Future (shift (cardFrame 1) (eastCenter m)):=shift_future _ hf.1 hf.2.2 (ray_actual m).2
  have H' :=close_triangle unitK_future hx hV hc (close_symm H)
  have he:closeSq (2^21) unitK (eastCenter m):=by
    have hb:closeSq (2^21) (shift (cardFrame 1) unitK) (shift (cardFrame 1) (eastCenter m)):=by rw [card_origin];exact H'
    exact (shift_close _ hf.1 _ _ _).mp hb
  have hh:=ray_index_order (by decide : (0:Int)<2^21) he small_goal_radius.2.2
  omega

theorem far_ray_no_walk {T:Frame} (hT:frameValid T) {m:Nat} (hm:16≤m) {x:Vec}
    (hx:Future x) (hc:closeSq (2^8) unitK x) {n:Nat} (hn:n≤6):
    ¬Walk (shift T (shift (cardFrame 1) (eastCenter m))) (shift T x) n := by
  intro H
  obtain ⟨hu,hv,hclose⟩:=walk_close H
  have hpow : ∀ k:Fin 7,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^6:=by decide
  have hclose':closeSq (4^6) (shift T (shift (cardFrame 1) (eastCenter m))) (shift T x):=
    close_mono hu hv (hpow ⟨n,by omega⟩).1 (hpow ⟨n,by omega⟩).2 hclose
  exact far_ray_goal_gap hm hx hc ((shift_close _ hT.1 _ _ _).mp hclose')

theorem goal_spoke_ball {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {m:Nat} (hm:16≤m) {p q e v:Nat}
    (hp:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) (shift (cardFrame 1) (eastCenter m)))=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (H:InBall (packedAtlas G hI B) p q):
    q≠e∧q≠v := by
  let fs:=packedAtlas G hI B
  let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  have hT:=macro_valid (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  obtain ⟨n,hn,Hw⟩:=ball_walk_index (packed_frame_valid G hI B (indexed_center hp).2.2) H
  rw [(indexed_center hp).2.1] at Hw
  constructor
  · intro h
    subst q
    rw [(indexed_center he).2.1] at Hw
    exact far_ray_no_walk hT hm goalSmall.1.1 small_goal_radius.1 (by omega) Hw
  · intro h
    subst q
    rw [(indexed_center hv).2.1] at Hw
    exact far_ray_no_walk hT hm goalSmall.2.1.1 small_goal_radius.2.1 (by omega) Hw

end HyperbolicBugma.PackedGoalFarGap
