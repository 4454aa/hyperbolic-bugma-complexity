import PackedStartPose
import PackedTagGeometry
namespace HyperbolicBugma.PackedStartPose
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.Game HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedLabels
open HyperbolicBugma.StartSiteFacts HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.LorentzCone HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.FermiStripClearance
open HyperbolicBugma.FermiGridEdgeGap HyperbolicBugma.FermiGridSides
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.StripStockCore HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FieldMetric
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFrames

theorem terminal_box {S:GridScale} (p:Point) (d:Fin 4) :
    BoxTube S p.1 p.2 (chartFrame S p (nextFrame origin d.val)).c0 :=
  PackedSmallRegion.small_box (PackedTagGeometry.terminal_small d)

theorem anchor_box {S:GridScale} (p:Point) :
    BoxTube S p.1 p.2 (chartFrame S p origin).c0 := by
  apply PackedSmallRegion.small_box
  exact ⟨unitK_future,close_mono unitK_future unitK_future (by decide)
    (by decide : (1:Int)≤2^77) (HyperbolicBugma.ActualRoomSeparation.close_self unitK)⟩

theorem box_no_owner {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {idx:Nat}
    (H:BoxTube S p.1 p.2 (packedAtlas G hI B)[idx]!.c0)
    (Hforeign:∀ i,isLock I i→p≠lockSite B i):
    (lockFamily G hFar hI B).layout.owner idx=none:=by
  apply RegionFamily.no_owner
  intro i q hr he
  change lockRegion I i q=true at hr
  change lockAddress G hI B i q=idx at he
  have Hi:=(lock_region_spec.mp hr).1
  have hF:=(lock_region_frame G hFar hI B hr).2
  have hbox:=installed_native_box hF
  exact (distinct_box_no_contact (Hforeign i Hi) H hbox).1
    (congrArg (fun t=>(packedAtlas G hI B)[t]!.c0) he.symm)

theorem start_foreign {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) :
    ∀ i,isLock I i→socketSite B .start≠lockSite B i:=by
  intro i hi he
  have Hlock:siteRole hI B (lockSite B i)=.lock:=lockSite_role hI B hi
  rw [←he,start_site_plain hI B] at Hlock
  contradiction
end HyperbolicBugma.PackedStartPose
