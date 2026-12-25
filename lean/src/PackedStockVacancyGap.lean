import PackedTagGeometry
import FullAtlasFootprint
namespace HyperbolicBugma.PackedStockVacancyGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedRouteGap HyperbolicBugma.TailData
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmRay HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualArmTransport HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FieldMetric
open HyperbolicBugma.LorentzCone HyperbolicBugma.SampleMargins HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GuardGeometry
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.StrongOriginGuard
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedLabels HyperbolicBugma.PackedPrefixSeparation
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.PhiInequalities
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

def stockFrames : List Frame := lockFrames.toList.take 255

def stockGap (F G : Frame) : Bool :=
    ((dot F.c0 G.c0).sub (Z (4^3))).positive

def stockPrefixCheck (i : Fin 4) : Bool :=
  ((allPrefixFrames true i).drop 16).all (fun F=>stockFrames.all (stockGap F))

theorem stock_prefix_checked : ∀ i : Fin 4,stockPrefixCheck i=true := by native_decide

theorem stock_core_valid : stockFrames.all frameCheck=true := by native_decide

theorem stock_frame_valid {F : Frame} (h:F∈stockFrames) : frameValid F := by
  have hh:=List.all_eq_true.mp stock_core_valid F h
  simp only [frameCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem stock_gap_spec {F G : Frame} (hF:frameValid F) (hG:frameValid G) (h:stockGap F G=true) :
    ¬closeSq (4^3) F.c0 G.c0 := by
  intro hc
  have h1:=close_center_le (own_future hF) (own_future hG)
    (of_decide_eq_true hF.1).1 (of_decide_eq_true hG.1).1 (by decide) hc
  have hn: Lt (Z (4^3)) (dot F.c0 G.c0):=h
  have hb:=lt_trans_le hn h1
  unfold Lt at hb
  rw [show (Z (4^3)).sub (Z (4^3))=Phi.zero by decide] at hb
  contradiction

theorem prefix_stock_gap {i : Fin 4} {F G : Frame} (hF:F∈(allPrefixFrames true i).drop 16)
    (hG:G∈stockFrames) : ¬closeSq (4^3) F.c0 G.c0 := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp (stock_prefix_checked i) F hF) G hG
  have hf:F∈allPrefixFrames true i:=List.mem_of_mem_drop hF
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
  exact stock_gap_spec (prefix_frame_valid true i (List.mem_range.mp hj)) (stock_frame_valid hG) hh

theorem cut_stock_checked : ∀ i : Fin 4,stockFrames.all (stockGap (cutLocal true i))=true := by native_decide

theorem cut_stock_gap (i : Fin 4) {G : Frame} (hG:G∈stockFrames) :
    ¬closeSq (4^3) (cutLocal true i).c0 G.c0 :=
    stock_gap_spec (native_valid (cut_local_native true i)) (stock_frame_valid hG)
      (List.all_eq_true.mp (cut_stock_checked i) G hG)

theorem ball_walk_index {fs : Array Frame} {p q : Nat}
    (hp:frameValid fs[p]!) (h:InBall fs p q) : ∃ n≤3,Walk fs[p]!.c0 fs[q]!.c0 n := by
  obtain ⟨H,hH,he⟩:=h.2
  obtain ⟨n,hn,hw⟩:=ball_walk hp hH
  exact ⟨n,hn,by rw [he]; exact hw⟩

end HyperbolicBugma.PackedStockVacancyGap
