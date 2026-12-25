import GaugeFrameRuns
import GaugeSourceLive
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems

theorem sentinelFrameBridge_live {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : combinedAudit D Q R g root rev cut=true) (hlive : sourceLive R root)
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v) :
    Bridge g G root Root rev cut Cut (moduleRel R f off Root) :=
  sentinelFrameBridge (Cut:=Cut) hf hroot hstep hSweep hsz ha (sourceRun_live ha hlive) hinit he hv

theorem sentinelFrameRuns_live {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g G : Geometry} {f off : Nat→Nat}
    {root Root : State} {rev : Bool} {cut Cut : State→Bool} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hroot : related (fun q=>R q=true) f off root Root)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g G)
    (hSweep : SweepMatchOff (actionSweepGuard R g Q) f off g G)
    (hsz : g.rows.size≤G.rows.size)
    (ha : combinedAudit D Q R g root rev cut=true) (hlive : sourceLive R root)
    (hinit : Sentinel G Root e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hcut : ∀ s t, related (fun q=>R q=true) f off s t→cut s=Cut t) :
    (∀ {s n},Run g root rev cut (some s) n→
      ∃ t,Run G Root rev Cut (some t) n ∧ moduleRel R f off Root s t) ∧
    (∀ {t n},Run G Root rev Cut (some t) n→
      ∃ s,Run g root rev cut (some s) n ∧ moduleRel R f off Root s t) :=
  sentinelFrameRuns hf hroot hstep hSweep hsz ha (sourceRun_live ha hlive) hinit he hv hcut
end HyperbolicBugma.ReadAudit
