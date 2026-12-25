import PackedSmallQuery
import PackedWideAt
namespace HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.FermiQueryFamily HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.CrossingTransport
open HyperbolicBugma.PackedWideAt HyperbolicBugma.PriorityAtlas HyperbolicBugma.FrameUniqueness
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def goalEnemyFrame:Frame:=compose (cardFrame 3) (eastFrame 2)
def goalSupportFrame:Frame:=compose (cardFrame 3) (eastFrame 3)
def goalAttackFrame:Frame:=turnFrame (compose (cardFrame 3) (eastFrame 1)) 3

def supportOthers : List Vec:=
  (neighborsOf goalSupportFrame).filter (fun x=>x != goalEnemyFrame.c0)

theorem goal_local_checked :
    goalEnemyFrame.c0≠goalSupportFrame.c0 ∧
    (nextFrame goalEnemyFrame 1).c0=goalSupportFrame.c0 ∧
    (nextFrame goalAttackFrame 0).c0=unitK ∧
    (nextFrame goalAttackFrame 2).c0=goalEnemyFrame.c0 ∧
    goalEnemyFrame.c0∈ball3.map Frame.c0 ∧ goalSupportFrame.c0∈ball3.map Frame.c0 ∧ goalAttackFrame.c0∈ball3.map Frame.c0 := by native_decide

local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance

theorem goal_support_close_checked :
    supportOthers.all (fun q=>decide (Future q ∧ closeSq (2^20) unitK q))=true := by native_decide

theorem goal_support_far_checked :
    ¬closeSq (2^27) unitK (eastCenter 32) := by native_decide

theorem goal_support_small {q:Vec} (hq:q∈supportOthers) : PackedSmallQuery.SmallQuery q := by
  obtain ⟨hf,hb⟩:=of_decide_eq_true (List.all_eq_true.mp goal_support_close_checked q hq)
  exact ⟨hf,close_mono unitK_future hf (by decide) (by decide : (2^20:Int)≤2^77) hb⟩

theorem goal_support_finite :
    (List.range 32).all (fun n=>
      supportOthers.all (fun q=>!( (haloFrames (compose (cardFrame 1) (eastFrame n))).map Frame.c0).contains q))=true := by native_decide

theorem support_not_wide_positive {q:Vec} (hq:q∈supportOthers)
    {vs:List Vec} (hv:∀ v∈vs,∃ n,v=shift (cardFrame 1) (eastCenter n))
    (hactual:∀ v∈vs,Future v∧dot v v=Phi.one)
    {F:Frame} (hF:F∈widen vs) : F.c0≠q := by
  intro he
  obtain ⟨v,hv',hF'⟩:=List.mem_flatMap.mp hF
  obtain ⟨n,hn⟩:=hv v hv'
  obtain ⟨u,hu,hw⟩:=widen_near hactual hF
  -- The chosen widening frame is a rotation of the explicit positive ray frame.
  let D:=compose (cardFrame 1) (eastFrame n)
  have hD:=compose_valid (card_frame_valid 1) (east_frame_valid n)
  have hc:D.c0=v:=hn.symm
  have hi:=center_frame_spec (hactual v hv')
  have hQ:=of_decide_eq_true (List.all_eq_true.mp goal_support_close_checked q hq)
  by_cases hn':n<32
  · obtain ⟨K,hK,rfl⟩:=List.mem_map.mp hF'
    obtain ⟨j,hj⟩:=same_center_rotation D (centerFrame v) hD.1 hi.1.1
      (hc.trans hi.2.symm) hD.2.1 hi.1.2.1
    obtain ⟨A,hA,hAe⟩:=ball_rotate j hK
    have hm:q∈(haloFrames D).map Frame.c0:=by
      refine List.mem_map.mpr ⟨compose D A,List.mem_map.mpr ⟨A,hA,rfl⟩,?_⟩
      rw [←he,hj]
      change shift D A.c0=shift (compose D (rotationFrame j)) K.c0
      calc
        shift D A.c0 = shift D (shift (rotationFrame j) K.c0) := congrArg (shift D) hAe
        _ = shift (compose D (rotationFrame j)) K.c0 := shift_compose D (rotationFrame j) K.c0
    have H:=List.all_eq_true.mp (List.all_eq_true.mp goal_support_finite n (List.mem_range.mpr hn')) q hq
    change (!( (haloFrames D).map Frame.c0).contains q)=true at H
    simp [List.contains_iff_mem,hm] at H
  · have Hwalk:=halo_walk hi.1 hF'
    obtain ⟨k,hk,hW⟩:=Hwalk
    rw [hi.2,he] at hW
    obtain ⟨hvf,hqf,hnear⟩:=walk_close hW
    have hpow : ∀ k : Fin 4,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^3:=by decide
    have hnear':closeSq (4^3) q v:=close_mono hqf hvf (hpow ⟨k,by omega⟩).1
      (hpow ⟨k,by omega⟩).2 (close_symm hnear)
    have hh:=close_triangle unitK_future hqf hvf hQ.2 hnear'
    have hb:closeSq (2^27) unitK v:=by exact hh
    rw [hn] at hb
    have hp:(shift (cardFrame 1) unitK)=unitK:=by native_decide
    have hE:closeSq (2^27) unitK (eastCenter n):=
      (shift_close (cardFrame 1) (card_frame_valid 1).1 unitK (eastCenter n) _).mp (by simpa [hp] using hb)
    have hlt:=ray_index_order (by decide : 0<(2^27:Int)) hE goal_support_far_checked
    omega

end HyperbolicBugma.PackedGoalLocal
