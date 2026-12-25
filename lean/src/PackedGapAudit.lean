import NativeGapReverse
import PackedNoncutNoTags
namespace HyperbolicBugma.PackedGapAudit
open HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeGapReverse HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedNoncutNoTags HyperbolicBugma.GuardGeometry HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.RoomTransport
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def gapOf (lock:Bool):Nat→Nat→Nat×Nat:=if lock then lockGapPose else crossGapPose
theorem gap_prefix : ∀ lock:Bool,∀ i k:Fin 4,
 (sourceFrames lock)[(gapOf lock i.val k.val).1]!.c0=(prefixFrame lock (cutIndex lock i) (k.val+16)).c0:=by native_decide
theorem gap_not_cut : ∀ lock:Bool,∀ i:Fin 4,∀ k:Fin 4,k.val=1∨k.val=2→∀ j:Fin 4,
 (sourceFrames lock)[(gapOf lock i.val k.val).1]!.c0≠(HyperbolicBugma.PackedLabels.cutLocal lock j).c0:=by native_decide
theorem gap_in_query : ∀ lock:Bool,∀ i k:Fin 4,
 (gapOf lock i.val k.val).1<(sourceFrames lock).size ∧
 (if lock then lockQList19 else crossQList19).contains (sourceFrames lock)[(gapOf lock i.val k.val).1]!.c0=true:=by native_decide
theorem gap_mid_active : ∀ lock:Bool,∀ i k:Fin 4,k.val<3→activeR19 lock (gapOf lock i.val k.val).1=true:=by native_decide
theorem prefix_len19 : ∀ lock:Bool,∀ i:Fin 4,19<(allPrefixFrames lock i).length:=by native_decide
end HyperbolicBugma.PackedGapAudit
