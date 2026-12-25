import PackedGoalFarGap
import PackedGoalRayFinish
namespace HyperbolicBugma.PackedGoalFarClear
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone
open HyperbolicBugma.SampleMargins HyperbolicBugma.QuadraticOrder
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
set_option maxHeartbeats 50000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas


open HyperbolicBugma.PackedGoalFarGap HyperbolicBugma.PackedStartPose HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.FermiStrip HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.BoardTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.LongLock
open HyperbolicBugma.WideOrientationLift HyperbolicBugma.Game HyperbolicBugma.FullAtlasGeometry
attribute [local irreducible] lockFamily socketSite macroFrame rayFrame eastCenter cardFrame shift closeSq
theorem ball2_subset : ∀ H∈ball2,H∈ball3:=by
  have H:(ball2.all (fun F=>ball3.contains F))=true:=by native_decide
  exact fun F hf=>List.contains_iff_mem.mp (List.all_eq_true.mp H F hf)

theorem ray16_walk_box {S:GridScale} {t:Point} {y:Vec} {k:Nat} (hn:k≤6)
    (H:Walk (shift (macroFrame t.1 (S.row t.2)) (shift (cardFrame 1) (eastCenter 16))) y k):
    BoxTube S t.1 t.2 y := by
  let T:=macroFrame t.1 (S.row t.2)
  have hray:(rayFrame 16).c0=shift (cardFrame 1) (eastCenter 16):=(ray_local_checked (16:Fin 18)).1
  have Hclose:=walk_close H
  have hpow : ∀ k:Fin 7,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^6:=by decide
  have hnear:closeSq (4^6) (shift T (shift (cardFrame 1) (eastCenter 16))) y:=
    close_mono Hclose.1 Hclose.2.1 (hpow ⟨k,by omega⟩).1 (hpow ⟨k,by omega⟩).2 Hclose.2.2
  have hf:Future (rayFrame 16).c0:=(ray_local_checked (16:Fin 18)).2.1
  have hc:closeSq (2^44) unitK (rayFrame 16).c0:=by
    have hc:HyperbolicBugma.FermiGridSources.closeSq (2^44) unitK (rayFrame 16).c0:=(ray_local_checked (16:Fin 18)).2.2
    unfold closeSq
    exact hc
  have hsmall:Future (rayFrame 16).c0∧closeSq (2^77) unitK (rayFrame 16).c0:=
    ⟨hf,close_mono unitK_future hf (by decide) (by decide : (2^44:Int)≤2^77) hc⟩
  have hcenter:=query_anchor_near (S:=S) (p:=t) hsmall
  rw [hray] at hcenter
  refine ⟨Hclose.2.1,?_⟩
  have hk:closeSq (2^90) (anchor t.1 (S.row t.2)) y:=
    close_triangle (anchor_actual t.1 (S.row t.2)).2 Hclose.1 Hclose.2.1 hcenter hnear
  have hK : (2^90:Int)≤(2^64)*S.R:=by have :=S.hT;have :=S.hRT;omega
  have hfinal:=close_mono (anchor_actual t.1 (S.row t.2)).2 Hclose.2.1 (by decide) hK hk
  unfold closeSq at hfinal
  exact hfinal

theorem ray16_clear {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p e eh v vh:Nat} {stocks:Nat→Stock}
    (hp:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) (rayFrame 16).c0)=some p)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v) :
    ∀ i,InBallTwo (packedAtlas G hI B) p i → ∀ j,InBall (packedAtlas G hI B) i j →
      Vacant (fullG (packedAtlas G hI B))
        (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v j := by
  intro i hi j hj
  let fs:=packedAtlas G hI B
  let t:=socketSite B .goal
  let T:=macroFrame t.1 (S.row t.2)
  have hT:=macro_valid t.1 (S.row t.2)
  have hi':InBall fs p i:=⟨hi.1,by obtain ⟨F,hF,he⟩:=hi.2;exact ⟨F,ball2_subset F hF,he⟩⟩
  have hIF:frameValid fs[i]!:=packed_frame_valid G hI B (by rw [getElem!_pos fs i hi.1];exact Array.mem_toList.mpr (Array.getElem_mem hi.1))
  obtain ⟨m,hm,Hm⟩:=ball_walk_index (packed_frame_valid G hI B (indexed_center hp).2.2) hi'
  obtain ⟨n,hn,Hn⟩:=ball_walk_index hIF hj
  have H:=walk_trans Hm Hn
  have hray:(rayFrame 16).c0=shift (cardFrame 1) (eastCenter 16):=(ray_local_checked (16:Fin 18)).1
  rw [(indexed_center hp).2.1,hray] at H
  have hje:j≠e:=by
    intro h;subst j
    rw [(indexed_center he).2.1] at H
    exact far_ray_no_walk hT (by decide : 16≤16) goalSmall.1.1 small_goal_radius.1 (by omega) H
  have hjv:j≠v:=by
    intro h;subst j
    rw [(indexed_center hv).2.1] at H
    exact far_ray_no_walk hT (by decide : 16≤16) goalSmall.2.1.1 small_goal_radius.2.1 (by omega) H
  have hB:BoxTube S t.1 t.2 fs[j]!.c0:=ray16_walk_box (by omega) H
  have hFar':∀ j lock i,∀ u∈(G.device j lock).arms i,¬HyperbolicBugma.FermiGridSources.closeSq (2^88) unitK u:=by
    intro j lock i u hu hc
    apply hFar j lock i u hu
    unfold closeSq
    exact hc
  have hj0: (lockFamily G hFar hI B).layout.owner j=none:=by
    have H:=box_no_owner G hFar' hI B hB (goal_foreign hI B)
    exact H
  refine ⟨by rw [full_rows,atlas_row_size];exact hj.1,hje,hjv,?_⟩
  simp [stationary,hj0,goalStock,hje,hjv]

end HyperbolicBugma.PackedGoalFarClear
