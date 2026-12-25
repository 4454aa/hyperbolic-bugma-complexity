import LongSharedDefs
import GaugeCertifiedRuns
import GuardSweepAudit19
import CompactCachedMask
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem eventsAt_contacts1 (rows : Array Row) (p d h : Nat) :
    eventsAt rows p d h=LongLock.contacts rows events1 p d h := by
  rw [←HyperbolicBugma.EmptyFastBridge.contacts_canonical]
  rfl

theorem cross_sweep_contract19 {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (hm : ProtectedEmbed A crossFrames ts crossQ19)
    (hsweep : ∀ p d h,G.sweep p d h 1=some (LongLock.contacts (fromFrames ts).rows events1 p d h)) :
    SweepMatchOff (actionSweepGuard crossR19 CrossingTransport.crossingGeometry crossLocalSweeps)
      (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) CrossingTransport.crossingGeometry G := by
  intro p d h k hc
  simp only [actionSweepGuard,Bool.and_eq_true,decide_eq_true_eq,crossLocalSweeps,beq_iff_eq] at hc
  obtain ⟨⟨⟨hp,hd,hh,_⟩,_⟩,hk⟩:=hc
  subst k
  rw [show heading (fun _=>0) p d=d by simp [heading,Nat.mod_eq_of_lt hd],
      show heading (fun _=>0) p h=h by simp [heading,Nat.mod_eq_of_lt hh],hsweep]
  have hsrc : CrossingTransport.crossingGeometry.sweep p d h 1=
      some (eventsAt (fromFrames crossFrames).rows p d h) := by
    have hrows:=crossing_actual_rows
    change some (eventsAt CrossingTransport.crossingGeometry.rows p d h)=_
    rw [hrows]
  rw [hsrc]
  try simp only [Option.map_some]
  rw [←eventsAt_contacts1]
  exact congrArg some (crossing_contacts_match19 hm hp hd hh)

def initialLiveCheck (R : Nat→Bool) (s : State) : Bool :=
  s.status==0 && s.cells[s.player]!.id==1 && regionNoEnemyB R s
theorem initialLiveCheck_sound {R : Nat→Bool} {s : State} (h : initialLiveCheck R s=true) :
    sourceLive R s := by
  simp only [initialLiveCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,regionNoEnemyB_sound h.2⟩

theorem crossRootLive_checked : crossRootCases.all (fun r=>initialLiveCheck crossR19 r.1)=true := by native_decide
theorem crossRootLive {i : Nat} {rev : Bool} {s : State} (hi : i<4) (hs : initial i rev=some s) :
    sourceLive crossR19 s :=
  initialLiveCheck_sound (List.all_eq_true.mp crossRootLive_checked (s,rev) (crossRootCases_mem hi hs))

/-- Actual crossing first-return simulation in an arbitrary protected
chart of a global board, including all remote parked inventory. -/
theorem cross_actual_frame_runs {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (hm : ProtectedEmbed A crossFrames ts crossQ19)
    (hG : G.rows=(fromFrames ts).rows)
    (hsweep : ∀ p d h,G.sweep p d h 1=some (LongLock.contacts (fromFrames ts).rows events1 p d h))
    {i : Nat} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hi : i<4) (hs : initial i rev=some s)
    (hroot : related (fun q=>crossR19 q=true) (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s Root)
    (hsz : CrossingTransport.crossingGeometry.rows.size≤G.rows.size)
    (ha : crossSharedAudit=true)
    (hinit : Sentinel G Root e eh v vh)
    (he : ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) e)
    (hv : ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) v)
    (hcut : ∀ s t,related (fun q=>crossR19 q=true) (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s t→
      CrossingTheorems.isCut s=Cut t) :
    (∀ {u k},Run CrossingTransport.crossingGeometry s rev CrossingTheorems.isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run CrossingTransport.crossingGeometry s rev CrossingTheorems.isCut (some u) k ∧
        moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) := by
  exact sentinelFrameRuns_live_certified hm.injective hroot
    (allDirectionMatchOff (cross_step_match19 hm hG)) (cross_sweep_contract19 hm hsweep)
    hsz (crossShared_certified ha hi hs) (crossRootLive hi hs) hinit he hv hcut
end HyperbolicBugma.GuardGeometry
