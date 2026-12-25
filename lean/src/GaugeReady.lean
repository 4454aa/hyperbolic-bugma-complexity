import GaugeOutsideSweep
import RemoteSettlement
import GuardedTail
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.RemoteSettlement

/-- A remote sentinel in the initial target survives every write confined
to the active module, provided the source's active cells have no enemy.
The initial global board need not otherwise be empty. -/
theorem sentinel_outside {R : Nat→Bool} {f off : Nat→Nat} {g' : Geometry}
    {s t u : State} {e eh v vh : Nat}
    (hinit : Sentinel g' t e eh v vh)
    (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hout : Outside (imageRegion R f) t u)
    (hm : related (fun q=>R q=true) f off s u)
    (hlocal : ∀ q,R q=true→enemy s.cells[q]!.id=false) :
    Sentinel g' u e eh v vh := by
  refine ⟨hinit.sizePos,by rw [hout.1]; exact hinit.enemyBound,by rw [hout.1]; exact hinit.heartBound,hinit.distinct,?_,?_,hinit.stepSupport,?_⟩
  · rw [hout.2 e hinit.enemyBound he]; exact hinit.enemyCell
  · rw [hout.2 v hinit.heartBound hv]; exact hinit.supportCell
  · intro q hq hqe
    by_cases hr : imageRegion R f q
    · obtain ⟨p,hp,rfl⟩:=hr
      rw [related_id hm hp,hlocal p hp] at hqe
      contradiction
    · have hq0 : q<t.cells.size := by rwa [←hout.1]
      rw [hout.2 q hq0 hr] at hqe
      exact hinit.uniqueEnemy q hq0 hqe

theorem ready_outside {R : Nat→Bool} {f off : Nat→Nat} {g' : Geometry}
    {s t u : State} {e eh v vh : Nat}
    (hinit : Sentinel g' t e eh v vh)
    (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hout : Outside (imageRegion R f) t u)
    (hm : related (fun q=>R q=true) f off s u)
    (hlocal : ∀ q,R q=true→enemy s.cells[q]!.id=false) :
    FinishReady g' u := by
  have h := sentinel_outside hinit he hv hout hm hlocal
  refine ⟨sentinel_supported h,⟨e,indices_mem.mpr h.enemyBound,?_⟩⟩
  rw [h.enemyCell]
  rfl
end HyperbolicBugma.ReadAudit
