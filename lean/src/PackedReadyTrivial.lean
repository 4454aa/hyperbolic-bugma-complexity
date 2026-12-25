import PackedReadyPose
import PackedGapVacant
namespace HyperbolicBugma.PackedReadyTrivial
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGoalFarRay
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGoalFarFinish
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma.EndpointReadyReduction
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedGapVacant HyperbolicBugma.PackedCutLabels HyperbolicBugma.PlainSiteLabels
set_option maxHeartbeats 100000

theorem branch_no_lock {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i:Nat} (hi:isBranch I i):
    siteRole hI B (lockSite B i)≠.lock:=by
  intro h
  obtain ⟨j,hj,he⟩:=lock_site_exists hI B h
  have hx:=congrArg Prod.fst he
  change 6*(socketPort B (.device ⟨i,0⟩)).block+2=6*(socketPort B (.device ⟨j,0⟩)).block+2 at hx
  have hb:(socketPort B (.device ⟨i,0⟩)).block=(socketPort B (.device ⟨j,0⟩)).block:=by omega
  have H:=same_block_descriptor B (show (Socket.device ⟨i,0⟩).valid I from Or.inr ⟨hi,by change 0<3;decide⟩)
    (show (Socket.device ⟨j,0⟩).valid I from Or.inl hj) hb
  have heq:i=j:=H.1
  subst j
  obtain ⟨a,ha⟩:=hj
  unfold isBranch at hi
  rw [ha] at hi
  cases (Option.some.inj hi)

theorem hub_center_eq {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (p:Port) (u v:Fin 4):
    readyCenter S hI B (.hub p u)=readyCenter S hI B (.hub p v):=rfl

theorem branch_center_eq {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p q:Port} (H:branchEdge I p q):
    readyCenter S hI B (.device p)=readyCenter S hI B (.device q):=by
  have hr:siteRole hI B (lockSite B p.block)≠.lock:=branch_no_lock hI B H.1
  rcases p with ⟨i,u⟩;rcases q with ⟨j,v⟩
  have he:i=j:=H.2.1
  subst j
  change shift (macroFrame (socketSite B (.device ⟨i,u⟩)).1 (S.row (socketSite B (.device ⟨i,u⟩)).2)) (if siteRole hI B (socketSite B (.device ⟨i,u⟩))=.lock then (cutLocal true u).c0 else unitK)=
    shift (macroFrame (socketSite B (.device ⟨i,v⟩)).1 (S.row (socketSite B (.device ⟨i,v⟩)).2)) (if siteRole hI B (socketSite B (.device ⟨i,v⟩))=.lock then (cutLocal true v).c0 else unitK)
  simp only [device_site_same,if_neg hr]

theorem hub_lift {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {e eh v vh:Nat}
    {s:State} {stocks:Nat→Stock} {p:Port} {u v':Fin 4}
    (H:ready G hFar hI B e eh v vh s (.hub p u) stocks):
    ready G hFar hI B e eh v vh s (.hub p v') stocks:=H

theorem branch_lift {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {e eh v vh:Nat}
    {s:State} {stocks:Nat→Stock} {p q:Port}
    (H:ready G hFar hI B e eh v vh s (.device p) stocks) (hb:branchEdge I p q):
    ready G hFar hI B e eh v vh s (.device q) stocks:=by
  unfold ready at H ⊢
  rwa [←branch_center_eq hI B hb]

end HyperbolicBugma.PackedReadyTrivial
