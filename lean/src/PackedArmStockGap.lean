import PackedStockVacancyGap
namespace HyperbolicBugma.PackedArmStockGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.PackedStockVacancyGap HyperbolicBugma.StrongOriginGuard
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldMetric HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedSmallRegion HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.NativePrefixFrames
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

theorem stock_small_checked : stockFrames.all (fun F=>guardChecked69 F.c0)=true := by native_decide

theorem stock_small {F : Frame} (hF:F∈stockFrames) : Future F.c0 ∧ closeSq (2^69) unitK F.c0 :=
  guard_checked69_close (List.all_eq_true.mp stock_small_checked F hF)

theorem own_arm_stock_no_walk {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (j : Nat) (i : Fin 4) {A : Frame} (ha:A∈widen ((G.device j true).arms i))
    {F : Frame} (hF:F∈stockFrames) {n : Nat} (hn:n≤3) : ¬Walk A.c0 F.c0 n := by
  let D:=G.device j true
  obtain ⟨v,hv,m,hm,hw⟩:=widen_near (fun v h=>⟨(D.armBound i v h).1,(D.armBound i v h).2.1⟩) ha
  intro h
  have hh:=walk_reverse (walk_trans hw h)
  obtain ⟨hf,hvf,hc⟩:=walk_close hh
  have hpow : ∀ k:Fin 7,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^6:=by decide
  have hc':=close_mono hf hvf (hpow ⟨m+n,by omega⟩).1 (hpow ⟨m+n,by omega⟩).2 hc
  have hc'' := close_triangle unitK_future hf hvf (stock_small hF).2 hc'
  exact hFar j true i v hv (close_mono unitK_future hvf (by decide) (by decide : (2:Int)*(2^69)*(4^6)≤2^88) hc'')

theorem same_site_arm_stock_no_walk {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (p : Point) (i : Fin 4) {A : Frame} (ha:A∈widen ((G.device p.2 true).arms i))
    {F : Frame} (hf:F∈stockFrames) {n : Nat} (hn:n≤3) :
    ¬Walk (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) F.c0) n :=
  no_walk_transport _ (macro_valid p.1 (S.row p.2)).1 (macro_valid p.1 (S.row p.2)).2.2
    (own_arm_stock_no_walk G hFar p.2 i ha hf hn)

theorem same_site_prefix_stock_no_walk {S : GridScale} (p : Point) {i : Fin 4}
    {A : Frame} (ha:A∈(allPrefixFrames true i).drop 16)
    {F : Frame} (hf:F∈stockFrames) {n : Nat} (hn:n≤3) :
    ¬Walk (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) F.c0) n := by
  apply no_walk_transport _ (macro_valid p.1 (S.row p.2)).1 (macro_valid p.1 (S.row p.2)).2.2
  intro h
  obtain ⟨hA,hB,hc⟩:=walk_close h
  have hpow:∀ k:Fin 4,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^3:=by decide
  exact prefix_stock_gap ha hf (close_mono hA hB (hpow ⟨n,by omega⟩).1 (hpow ⟨n,by omega⟩).2 hc)

end HyperbolicBugma.PackedArmStockGap
