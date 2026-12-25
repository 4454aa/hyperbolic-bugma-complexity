import CompactDirectionContract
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
set_option maxHeartbeats 2000000
attribute [local irreducible] compactGeometry compactIndex lockFrame lockRows

theorem canonical2_members : events2.all (fun e=>(canonical 2 touched2).contains e)=true := by native_decide

/-- Strong source sweep guard is admissible by actionReadsD_guardedQ;
it supplies exactly the three additional hypotheses of the concrete
normalized sweep table theorem. -/
def compactStrongSweepQ (rev : Bool) :=
  actionSweepGuard compactR (normalizedCompactGeometry rev) (normalizedCompactQ rev)

theorem compact_sweep_guard_contract {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry}
    (hsweep : ∀ p d h k,k=1∨k=2 →
      g'.sweep p d h k=some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h)) :
    ∀ p d h k,compactStrongSweepQ (b==1) p d h k=true →
      g'.sweep (compactIndex n l b p) (heading (compactOff n l b) p d) (heading (compactOff n l b) p h) k =
        ((normalizedCompactGeometry (b==1)).sweep p d h k).map (List.map (mapEvent (compactIndex n l b) (compactOff n l b))) := by
  intro p d h k hguard
  simp only [compactStrongSweepQ,actionSweepGuard,Bool.and_eq_true,decide_eq_true_eq] at hguard
  obtain ⟨⟨⟨hp,hd,hh,hodd⟩,hs⟩,hq⟩ := hguard
  have hslot:=compactR_slot hp
  have hq0 : compactSweepQ p (normalizedHeading (b==1) d) (normalizedHeading (b==1) h) k=true := by
    cases hrev : (b==1) <;> simp [normalizedCompactQ,normalizedHeading,mirroredSweepQ,mirrorHeading_valid hd,mirrorHeading_valid hh,hrev] at hq ⊢ <;> exact hq
  have hk : k=1∨k=2 := by
    by_cases h1 : k=1
    · exact Or.inl h1
    by_cases h2 : k=2
    · exact Or.inr h2
    simp [compactSweepQ,h1,h2] at hq0
  have hsn := compact_normal_step (b==1) hslot.1 (normalizedHeading_lt (b==1) hd)
  rw [normalizedHeading_involution] at hsn
  rw [normalized_compact_step,hsn] at hs
  have hs0 : (step compactGeometry p (normalizedHeading (b==1) d)).isSome=true := by
    simpa using hs
  have hqueries : ∀ e∈(if k=1 then events1 else events2),
      compactQuery (baseTransform (fromFrames compactFrames).rows[p]! (normalizedHeading (b==1) d) (normalizedHeading (b==1) h) e.center) := by
    intro e he
    rw [←compact_source_base hslot.1]
    rcases hk with rfl|rfl
    · rw [if_pos rfl] at he
      exact compactSweepQ_sound1 hq0 e (by simpa [HyperbolicBugma.EmptyFastBridge.contacts_canonical] using he)
    · rw [if_neg (by decide : 2≠1)] at he
      exact compactSweepQ_sound2 hq0 e (List.contains_iff_mem.mp (List.all_eq_true.mp canonical2_members e he))
  rw [hsweep _ _ _ _ hk]
  exact compact_sweep_rotation hn hl hb hslot hd hh (by omega) hs0 hk hqueries

end HyperbolicBugma.GlobalTransport
