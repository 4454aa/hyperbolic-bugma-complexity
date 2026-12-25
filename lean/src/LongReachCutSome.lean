import LongActualFrameRuns
import GaugeReachCutSome
import CellList
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.LongLock
open HyperbolicBugma.CellList
open HyperbolicBugma.CrossingTransport (poseFor sentinel)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses

theorem long_actual_reachCut_some {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (hm : ProtectedEmbed A lockFrames ts lockQ19)
    (hG : G.rows=(fromFrames ts).rows)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      G.sweep p d h k=some (contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h))
    {r : Stock} {i : Nat} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hr : r∈inventory) (hi : i<4) (hs : rootState r i rev=some s)
    (hroot : related (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s Root)
    (hsz : longGeometry.rows.size≤G.rows.size)
    (ha : ∀ b,b<4→longSharedBatchAudit b=true)
    (hinit : Sentinel G Root e eh v vh)
    (he : ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) e)
    (hv : ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) v)
    (hcut : ∀ s t,lockR19 s.player=true→related (fun q=>lockR19 q=true)
       (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→LongLock.isCut s=Cut t) :
    (∀ {u k},Run longGeometry s rev LongLock.isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run longGeometry s rev LongLock.isCut (some u) k ∧ moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) := by
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
    intro w k d hw hc hd hskip
    exact long_all_certified ha hr hi hs hw hc hd hskip
  have hL:=longRootLive hr hi hs
  have hbri : Bridge longGeometry G s Root rev LongLock.isCut Cut
      (moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root) := by
    intro w W k d hw hW hc hd hskip
    exact sentinelFrameBridge_live_certified (Cut:=Cut) hm.injective hroot
      (allDirectionMatchOff (lock_step_match19 hm hG)) (long_sweep_contract19 hm hsweep)
      hsz hcert hL hinit he hv hw hW hc hd hskip
  have hc : ReachCut longGeometry s rev LongLock.isCut Cut
      (moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root) := by
    intro w W k hw hW
    exact certifiedReachCut_some hcert hL hcut hw hW
  have hstatus : ∀ s t,moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some_reachCut hc hstatus hbri h,fun h=>reflect_some_reachCut hc hstatus hbri h⟩

end HyperbolicBugma.GuardGeometry
