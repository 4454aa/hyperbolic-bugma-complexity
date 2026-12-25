import PackedRouteGap
namespace HyperbolicBugma.PackedNativeCover
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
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
set_option maxRecDepth 2048
set_option maxHeartbeats 100000

def coreLocal (lock : Bool) : List Vec := if lock then lockGadget.core else crossGadget.core

def nativePrefixCenters (lock : Bool) (i : Fin 4) : List Vec := (allPrefixFrames lock i).map Frame.c0

def prefixOuter (lock : Bool) (i : Fin 4) : List Vec := (nativePrefixCenters lock i).drop 16

def noContactB (u v : Vec) : Bool := !(u==v) && !computedAdj u v

def nativeCoverB (lock : Bool) : Bool :=
  let ss:=centersSet ((coreLocal lock)++((List.finRange 4).flatMap (nativePrefixCenters lock)))
  (nativeFrames lock).all (fun F=>ss.contains F.c0)

theorem native_covered : ∀ lock : Bool,nativeCoverB lock=true := by native_decide

theorem native_core_or_prefix {lock : Bool} {F : Frame} (hF:F∈nativeFrames lock) :
    F.c0∈coreLocal lock∨∃ i : Fin 4,F.c0∈nativePrefixCenters lock i := by
  have hh:=native_covered lock
  unfold nativeCoverB at hh
  have h:=List.all_eq_true.mp hh F hF
  rw [centersSet_contains,List.contains_iff_mem] at h
  rcases List.mem_append.mp h with h|h
  · exact Or.inl h
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    exact Or.inr ⟨i,hi⟩

end HyperbolicBugma.PackedNativeCover
