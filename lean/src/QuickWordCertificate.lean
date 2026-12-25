import WordPointTemplates
import WireCertificateLink
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 1000000

def quickGeometryClear (A : Atlas) (gi u d : Nat) : Bool :=
  decide (u<4*A.rows.size ∧ d<4) &&
    (queries A u).all (wordAllowed gi) &&
    (quickWordPoints A u d).all (fun x=>wordAllowed gi x && !parkedCells.contains x && x != goalCells[0]! && x != goalCells[1]!)

theorem direct_frame_gram {u : Nat} (h : u<4*(directPeriodicAtlas 4).rows.size) :
    gramValid (directPeriodicAtlas 4).frames[u/4]! = true := by
  rw [directPeriodicAtlas_eq] at h ⊢
  have hu : u/4<(periodicFrames 4).length := by
    simp [periodicAtlas,fromFrames] at h
    omega
  change gramValid (periodicFrames 4).toArray[u/4]! = true
  rw [getElem!_pos _ (u/4) (by simpa using hu)]
  exact List.all_eq_true.mp (periodic_gram 4) _ (by simp)

theorem quickGeometryClear_eq (gi u d : Nat) :
    quickGeometryClear (directPeriodicAtlas 4) gi u d=geometryActionClear (directPeriodicAtlas 4) gi u d := by
  unfold quickGeometryClear geometryActionClear
  by_cases h : u<4*(directPeriodicAtlas 4).rows.size ∧ d<4
  · rw [quickWordPoints_eq (direct_frame_gram h.1)]
  · simp [h]

def quickDirectStep (A : Atlas) (gi u d : Nat) : Option Nat :=
  if quickGeometryClear A gi u d then quickFastStep A (u/4) (u%4) d else none

theorem quickDirectStep_eq (gi u d : Nat) :
    quickDirectStep (directPeriodicAtlas 4) gi u d=directSafeStep (directPeriodicAtlas 4) gi u d := by
  unfold quickDirectStep directSafeStep
  rw [quickGeometryClear_eq,quick_fast_eq _ _ _ _ (by omega)]
end HyperbolicBugma.GlobalTransport
