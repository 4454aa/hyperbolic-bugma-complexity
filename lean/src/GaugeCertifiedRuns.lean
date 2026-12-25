import GaugeFrameRunsLive
import SharedRootAudit
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.ScanFrame HyperbolicBugma.OutsideBasic HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
theorem sourceRun_live_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (ha : CertifiedActions D Q R g root rev cut) (hroot : sourceLive R root)
    {v : FirstReturn.Vertex} {n : Nat} (hr : Run g root rev cut v n) :
    sourceLive R (v.getD root) := by
  induction hr with
  | nil=>exact hroot
  | snoc hr hc hd hskip he hs ih=>
    obtain ⟨hread,_,hno⟩:=ha hr hc hd hskip
    exact step_sourceLive ih.1 hd hread hno he hs
theorem sentinelFrameBridge_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : CertifiedActions D Q R g root rev cut)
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
  obtain ⟨hread,hax,hno⟩ := ha hw hcut hd hskip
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
theorem sentinelFrameRuns_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : CertifiedActions D Q R g root rev cut)
    (hsource : ∀ {w n},Run g root rev cut w n →
      (w.getD root).status=0 ∧ (w.getD root).cells[(w.getD root).player]!.id=1 ∧
      regionNoEnemy R (w.getD root))
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hcut : ∀ s t, related (fun q=>R q=true) f off s t→cut s=Cut t) :
    (∀ {s n},Run g root rev cut (some s) n→
      ∃ t,Run G Root rev Cut (some t) n ∧ moduleRel R f off Root s t) ∧
    (∀ {t n},Run G Root rev Cut (some t) n→
      ∃ s,Run g root rev cut (some s) n ∧ moduleRel R f off Root s t) := by
  have hb : Bridge g G root Root rev cut Cut (moduleRel R f off Root) := sentinelFrameBridge_certified (Cut:=Cut) hf hroot hstep hSweep hsz ha hsource hinit he hv
  have hc : ∀ s t,moduleRel R f off Root s t→cut s=Cut t := fun s t h=>hcut s t h.1
  have hs : ∀ s t,moduleRel R f off Root s t→s.status=t.status := fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some hc hs hb h,fun h=>reflect_some hc hs hb h⟩
theorem sentinelFrameBridge_live_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : CertifiedActions D Q R g root rev cut) (hlive : sourceLive R root)
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v) :
    Bridge g G root Root rev cut Cut (moduleRel R f off Root) :=
  sentinelFrameBridge_certified (Cut:=Cut) hf hroot hstep hSweep hsz ha (sourceRun_live_certified ha hlive) hinit he hv

theorem sentinelFrameRuns_live_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : CertifiedActions D Q R g root rev cut) (hlive : sourceLive R root)
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hcut : ∀ s t, related (fun q=>R q=true) f off s t→cut s=Cut t) :
    (∀ {s n},Run g root rev cut (some s) n→
      ∃ t,Run G Root rev Cut (some t) n ∧ moduleRel R f off Root s t) ∧
    (∀ {t n},Run G Root rev Cut (some t) n→
      ∃ s,Run g root rev cut (some s) n ∧ moduleRel R f off Root s t) :=
  sentinelFrameRuns_certified hf hroot hstep hSweep hsz ha (sourceRun_live_certified ha hlive) hinit he hv hcut
end HyperbolicBugma.ReadAudit
