import ProtectedQueryCoverage
import CutQueryExtendedArms
import ActualRouteFrames
namespace HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.TailPrefixData HyperbolicBugma.TailFrame
open HyperbolicBugma.TailGlue HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.GuardGeometry HyperbolicBugma.ProtectedQueryCoverage
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def nativeFrames (lock : Bool) : List Frame :=
  if lock then HyperbolicBugma.LongLock.cells else HyperbolicBugma.CrossingTransport.crossingCells

def prefixFrame (lock : Bool) (i : Fin 4) (j : Nat) : Frame :=
  if lock then walkAxis j actualLock[(portOrder true i).val]![0]!
  else walkAxis j actualCross[(portOrder false i).val]![0]!

def allPrefixFrames (lock : Bool) (i : Fin 4) : List Frame :=
  (List.range (cutPrefix lock i).length).map (prefixFrame lock i)

theorem prefix_frame_center (lock : Bool) (i : Fin 4) (j : Nat) :
    (prefixFrame lock i j).c0=oldCenter lock i j := by cases lock <;> rfl

theorem prefix_frame_succ (lock : Bool) (i : Fin 4) (j : Nat) :
    prefixFrame lock i (j+1)=nextFrame (prefixFrame lock i j) 2 := by cases lock <;> rfl

def frameCheck (F : Frame) : Bool := gramValid F && decide (HyperbolicBugma.GramInverse.det F=Phi.one) && F.c0.k.positive

-- Native verification at fixed finite templates, not at input-dependent grids.
theorem prefix_frames_checked :
    ∀ lock : Bool,∀ i : Fin 4,(allPrefixFrames lock i).all frameCheck=true := by native_decide

theorem prefix_frame_valid (lock : Bool) (i : Fin 4) {j : Nat} (hj : j<(cutPrefix lock i).length) :
    frameValid (prefixFrame lock i j) := by
  have hmem : prefixFrame lock i j∈allPrefixFrames lock i :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have h:=List.all_eq_true.mp (prefix_frames_checked lock i) _ hmem
  simp only [frameCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def nativeOpenSet (lock : Bool) := centersSet ((nativeFrames lock).map Frame.c0)
def nativeQuerySet (lock : Bool) := centersSet (if lock then lockQList19 else crossQList19)

theorem prefix_preserves_queries :
    ∀ lock : Bool,∀ i : Fin 4,(allPrefixFrames lock i).all (fun F=>
      !((nativeQuerySet lock).contains F.c0) || (nativeOpenSet lock).contains F.c0)=true := by native_decide

theorem native_center_prefix_match :
    ∀ lock : Bool,∀ i : Fin 4,
      (prefixFrame lock i 0).c0∈(nativeFrames lock).map Frame.c0 := by native_decide

theorem prefix_end_center (lock : Bool) (i : Fin 4) :
    (prefixFrame lock i ((cutPrefix lock i).length-1)).c0=cutCell lock i := by
  rw [prefix_frame_center]
  exact (common_cut_end lock i).2.2.symm

end HyperbolicBugma.NativePrefixFrames
