import GaugeSentinelOutsideAction
import GaugeSentinelAction
import CompactCombinedDefs
import SweepGuardRefinement
import FrameRuns
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.ScanFrame HyperbolicBugma.OutsideBasic HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems

/-- Source board equality on the active module and target equality on
every inactive global cell. The latter is relative to the actual
entry state of this traversal, not an idealized empty board. -/
def moduleRel (R : Nat→Bool) (f off : Nat→Nat) (Root : State) (s t : State) : Prop :=
  related (fun q=>R q=true) f off s t ∧ Outside (imageRegion R f) Root t

theorem moduleRel_status {R : Nat→Bool} {f off : Nat→Nat} {Root s t : State}
    (h : moduleRel R f off Root s t) : s.status=t.status := h.1.2.2.symm

theorem frame_result_outside {R : Nat→Bool} {f off : Nat→Nat} {Root : State}
    {a b : Except String (Option State)}
    (hr : transitionResultRel (fun q=>R q=true) f off a b)
    (ho : ∀ t,b=.ok (some t)→Outside (imageRegion R f) Root t) :
    RRel (moduleRel R f off Root) a b := by
  cases a with
  | error e=>cases b <;> exact hr
  | ok x=>cases b with
    | error e=>cases x <;> exact hr
    | ok y=>
      cases x with
      | none=>cases y <;> exact hr
      | some s=>cases y with
        | none=>exact hr
        | some t=>exact ⟨hr,ho t rfl⟩

/-- Only the live source-prefix invariant is needed in addition to the
combined executable audit (actual direction, side sweeps, axial alignments,
and no local enemies at settlement). The initial global remote sentinel
and every dormant stock are transported by actual confined writes. -/
theorem sentinelFrameBridge {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : combinedAudit D Q R g root rev cut=true)
    (hsource : ∀ {w n},Run g root rev cut w n →
      (w.getD root).status=0 ∧ (w.getD root).cells[(w.getD root).player]!.id=1 ∧
      regionNoEnemy R (w.getD root))
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v) :
    Bridge g G root Root rev cut Cut (moduleRel R f off Root) := by
  intro w W n d hw hW hcut hd hskip
  have hbase : moduleRel R f off Root root Root := ⟨hroot,OutsideBasic.refl _ _⟩
  have hr := getD_rel hbase hW
  have hs := hsource hw
  have hsent := sentinel_outside hinit he hv hr.2 hr.1 hs.2.2
  obtain ⟨hread,hax,hno⟩ := combined_action ha hw hcut hd hskip
  have hread' := actionReadsD_guardedQ hread
  let S:=w.getD root
  have hno' : ∀ q td,step g S.player ((S.cells[S.player]!.h+d)%4)=some (q,td)→
      ∀ a,beginPush g S q td=some a→tailNoEnemy R g S.player S.cells[S.player]!.h q td d (scan g S S.player) a :=
    fun q td hq a ha=>actionNoEnemyB_tail hs.1 hd hno hq ha
  have hact := action_checkedSentinel hf hr.1 hstep hSweep hsz hd hs.1 hs.2.1 hax hread' hno' hsent he hv
  apply frame_result_outside hact
  intro t ht
  exact OutsideBasic.trans hr.2
    (actionOutside_checkedSentinel hf hr.1 hstep hSweep hsz hd hs.1 hs.2.1 hax hread' hno' hsent he hv t ht)

/-- Bidirectional actual first-return trace theorem, with equality of
individual action counts and all parked global inventories unchanged. -/
theorem sentinelFrameRuns {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : combinedAudit D Q R g root rev cut=true)
    (hsource : ∀ {w n},Run g root rev cut w n →
      (w.getD root).status=0 ∧ (w.getD root).cells[(w.getD root).player]!.id=1 ∧
      regionNoEnemy R (w.getD root))
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hcut : ∀ s t, related (fun q=>R q=true) f off s t→cut s=Cut t) :
    (∀ {s n},Run g root rev cut (some s) n→
      ∃ t,Run G Root rev Cut (some t) n ∧ moduleRel R f off Root s t) ∧
    (∀ {t n},Run G Root rev Cut (some t) n→
      ∃ s,Run g root rev cut (some s) n ∧ moduleRel R f off Root s t) := by
  have hb : Bridge g G root Root rev cut Cut (moduleRel R f off Root) := sentinelFrameBridge (Cut:=Cut) hf hroot hstep hSweep hsz ha hsource hinit he hv
  have hc : ∀ s t,moduleRel R f off Root s t→cut s=Cut t := fun s t h=>hcut s t h.1
  have hs : ∀ s t,moduleRel R f off Root s t→s.status=t.status := fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some hc hs hb h,fun h=>reflect_some hc hs hb h⟩
end HyperbolicBugma.ReadAudit
