import CompactProtectedRows
import CompactIndexCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse HyperbolicBugma.AddressCoefficients
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compactFrames lockRows

def compactBackCheck : Bool :=
  (List.range compactFrames.size).all (fun p =>
    (List.range 4).all (fun d =>
      match step HyperbolicBugma.ReadAudit.compactOriginalGeometry p d with
      | none => true
      | some (q,h) => q<compactFrames.size && h<4 &&
        (neighborsOf compactFrames[q]!)[(h+2)%4]! == compactFrames[p]!.c0))
theorem compact_back_verified : compactBackCheck=true := by native_decide

theorem compact_back {g : Geometry} (hg : g.rows=lockRows) {p d q h : Nat}
    (hp : p<compactFrames.size) (hd : d<4) (hs : step g p d=some (q,h)) :
    q<compactFrames.size ∧ h<4 ∧ (neighborsOf compactFrames[q]!)[(h+2)%4]! = compactFrames[p]!.c0 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp compact_back_verified p (List.mem_range.mpr hp)) d (List.mem_range.mpr hd)
  have h0 : step HyperbolicBugma.ReadAudit.compactOriginalGeometry p d=some (q,h) := by
    unfold step at hs ⊢
    simp only [HyperbolicBugma.ReadAudit.compactOriginalGeometry] 
    rwa [hg] at hs
  rw [h0] at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩


end HyperbolicBugma.GlobalTransport
