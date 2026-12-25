import CrossActualFrameRuns
import CrossSharedVerified
import GaugeReachCutSome
import CellList
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CellList
open HyperbolicBugma.CrossingTransport (poseFor sentinel)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000


theorem cross_actual_reachCut_some {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (hm : ProtectedEmbed A crossFrames ts crossQ19)
    (hG : G.rows=(fromFrames ts).rows)
    (hsweep : ∀ p d h,G.sweep p d h 1=some (LongLock.contacts (fromFrames ts).rows events1 p d h))
    {i : Nat} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hi : i<4) (hs : initial i rev=some s)
    (hroot : related (fun q=>crossR19 q=true) (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s Root)
    (hsz : crossingGeometry.rows.size≤G.rows.size)
    (hinit : Sentinel G Root e eh v vh)
    (he : ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) e)
    (hv : ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) v)
    (hcut : ∀ s t,crossR19 s.player=true→related (fun q=>crossR19 q=true)
       (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s t→CrossingTheorems.isCut s=Cut t) :
    (∀ {u k},Run crossingGeometry s rev CrossingTheorems.isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run crossingGeometry s rev CrossingTheorems.isCut (some u) k ∧ moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) := by
  have hcert : CertifiedActions allLocalDirections crossLocalSweeps crossR19 crossingGeometry s rev CrossingTheorems.isCut := by
    intro w k d hw hc hd hskip
    exact crossShared_certified crossShared_verified hi hs hw hc hd hskip
  have hL:=crossRootLive hi hs
  have hbri : Bridge crossingGeometry G s Root rev CrossingTheorems.isCut Cut
      (moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root) := by
    intro w W k d hw hW hc hd hskip
    exact sentinelFrameBridge_live_certified (Cut:=Cut) hm.injective hroot
      (allDirectionMatchOff (cross_step_match19 hm hG)) (cross_sweep_contract19 hm hsweep)
      hsz hcert hL hinit he hv hw hW hc hd hskip
  have hc : ReachCut crossingGeometry s rev CrossingTheorems.isCut Cut
      (moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root) := by
    intro w W k hw hW
    exact certifiedReachCut_some hcert hL hcut hw hW
  have hstatus : ∀ s t,moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some_reachCut hc hstatus hbri h,fun h=>reflect_some_reachCut hc hstatus hbri h⟩

end HyperbolicBugma.GuardGeometry
