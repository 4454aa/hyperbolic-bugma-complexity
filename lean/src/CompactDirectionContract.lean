import CompactRotationStep
import CompactSweepRotation
import CompactSourceBase
import SweepGuardRefinement
import GaugeScan
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.PushFrame
open HyperbolicBugma.GuardedScan HyperbolicBugma.SweepFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
attribute [local irreducible] compactGeometry compactIndex lockFrame lockRows

def normalizedCompactD (rev : Bool) := if rev then mirroredD compactD else compactD
def normalizedCompactQ (rev : Bool) := if rev then mirroredSweepQ compactSweepQ else compactSweepQ

theorem compact_frames_size : compactFrames.size=257 := by native_decide

theorem compactR_slot {p : Nat} (hp : compactR p=true) : compactSlot p := by
  simp only [compactR,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hp
  have h : p<compactFrames.size := by rw [compact_frames_size];exact hp.1.1
  exact ⟨h,compact_slot_core h hp.1.2 hp.2⟩

theorem compact_D_query {p d : Nat} (hp : compactSlot p) (hD : compactD p d=true) :
    compactQuery ((neighborsOf compactFrames[p]!)[d]!) := by
  have hq:=(compactD_sound hD).2.2
  have hf : HyperbolicBugma.ReadAudit.compactFrames = compactFrames := by
    unfold HyperbolicBugma.ReadAudit.compactFrames compactFrames
    rfl
  have hpr : p<HyperbolicBugma.ReadAudit.compactFrames.size := by rw [hf]; exact hp.1
  rw [(HyperbolicBugma.ReadAudit.compact_coords_eq hpr).2.1,hf,row_neighbors_eq _ _ hp.1] at hq
  exact hq

theorem normalized_compact_step (rev : Bool) (p d : Nat) :
    step (normalizedCompactGeometry rev) p d=step (normalCompactGeometry rev) p d := by
  apply step_same_rows
  cases rev <;> rfl

/-- Actual global step interface for every direction certified by the
normalized source's exact consumption predicate. -/
theorem compact_direction_contract {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry} (hg' : g'.rows=(periodicAtlas n).rows) :
    DirectionMatchOff (normalizedCompactD (b==1)) (fun q=>compactR q=true)
      (compactIndex n l b) (compactOff n l b) (normalizedCompactGeometry (b==1)) g' := by
  intro p d hr hD hd
  have hp:=compactR_slot hr
  have hsrc : compactD p (normalizedHeading (b==1) d)=true := by
    cases hrev : (b==1) <;> simp [normalizedCompactD,normalizedHeading,mirroredD,mirrorHeading_valid hd,hrev] at hD ⊢ <;> exact hD
  rw [normalized_compact_step]
  exact compact_step_rotation hn hl hb hp hd (compact_D_query hp hsrc) hg'


end HyperbolicBugma.GlobalTransport
