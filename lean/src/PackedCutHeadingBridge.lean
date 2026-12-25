import PackedCutReadyBridge
import PackedPrefixPose
namespace HyperbolicBugma.PackedCutHeadingBridge
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox
open HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.StripCrossingView
open HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.PackedLabels
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.PackedCutLabels
open HyperbolicBugma.PackedCutLookup HyperbolicBugma.PackedNoncutNoTags HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.PackedGapLabels HyperbolicBugma.PackedCutExact HyperbolicBugma.PackedReadyPose
open HyperbolicBugma.PackedStartPose HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.PackedCutReadyBridge
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.FermiMacroFrames HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.CarrierActions HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore
open HyperbolicBugma.PackedPrefixPose HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames HyperbolicBugma.PackedAtlasValidity
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily fullG nativePoses cutLocal sourceFrames lockFrames crossFrames

theorem native_heading_check : ∀ lock:Bool,∀ i:Fin 4,
    (nativePoses lock)[i.val]!.2<4 ∧
    (nextFrame (sourceFrames lock)[(nativePoses lock)[i.val]!.1]! (nativePoses lock)[i.val]!.2).c0=
      (nextFrame (outwardFrame lock (cutIndex lock i) 16) 2).c0 := by native_decide

theorem opposite_port : ∀ j:Fin 4,
    shiftPort ⟨((unshiftPort 0 j).val+2)%4,by omega⟩ j=2:=by decide

theorem native_inward_heading {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) {k:Fin 4}
    (H:poseFrame (packedAtlas G hI B)
      (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (nativePoses lock)[i.val]!.1)
      (compose (macroFrame p.1 (S.row p.2)) (outwardFrame lock (cutIndex lock i) 16)) k):
    (k.val+2)%4=(nativePoses lock)[i.val]!.2:=by
  let fs:=packedAtlas G hI B
  let j:Nat:=(nativePoses lock)[i.val]!.1
  let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) fs
  let T:=macroFrame p.1 (S.row p.2)
  let F:=outwardFrame lock (cutIndex lock i) 16
  have hq:j<(sourceFrames lock).size∧queryLocal lock (sourceFrames lock)[j]!.c0:=by
    unfold j nativePoses
    exact local_cut_index (lock:=lock) (i:=i)
  obtain ⟨hbound,Hframe⟩:=(packed_protected_embed G hFar hI B hp hr).frame hq.1 hq.2
  have hc:fs[f j]! = compose T (sourceFrames lock)[j]!:=Hframe
  have hg:gramValid fs[f j]! =true:=(packed_frame_valid G hI B (by
    rw [getElem!_pos fs (f j) hbound];exact Array.mem_toList.mpr (Array.getElem_mem hbound))).1
  obtain ⟨u,hu,hk⟩:=H
  let d:Fin 4:=⟨(k.val+2)%4,by omega⟩
  let b:Fin 4:=⟨(nativePoses lock)[i.val]!.2,(native_heading_check lock i).1⟩
  have hD:shiftPort d u=2:=by
    have H:d=⟨((unshiftPort 0 u).val+2)%4,by omega⟩:=Fin.ext (by simp [d,hk])
    rw [H];exact opposite_port u
  have h1:(nextFrame fs[f j]! d.val).c0=shift T (nextFrame F 2).c0:=by
    rw [hu,neighboring_ports_rotate,hD,nextFrame_shift]
    rfl
  have h2:(nextFrame fs[f j]! b.val).c0=shift T (nextFrame F 2).c0:=by
    rw [hc,nextFrame_shift]
    exact congrArg (shift T) (native_heading_check lock i).2
  exact congrArg Fin.val (neighbor_injective fs[f j]! hg d b (h1.trans h2.symm))

end HyperbolicBugma.PackedCutHeadingBridge
