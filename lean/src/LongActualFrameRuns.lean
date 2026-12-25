import LongSharedDefs
import GaugeCertifiedRuns
import LongSweepIndexed
import CrossActualFrameRuns
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.LongLock
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem long_step_link {p d : Nat} (hp : lockR19 p=true)
    (hs : (step longGeometry p d).isSome=true) :
    longGeometry.rows[p]!.links[d]!.isSome=true := by
  have hi : p<longGeometry.rows.size := by
    rw [lock_actual_rows,atlas_row_size]
    exact lockR19_in hp
  unfold step at hs
  simp only [Array.getElem?_eq_getElem hi,bind,Option.bind] at hs
  rw [←getElem!_pos longGeometry.rows p hi] at hs
  cases hl : longGeometry.rows[p]!.links[d]! with
  | none=>simp [hl] at hs
  | some q=>rfl

theorem long_sweep_contract19 {A : ChartMove} {ts : Array Frame} {G : Geometry}
    (hm : ProtectedEmbed A lockFrames ts lockQ19)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      G.sweep p d h k=some (contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h)) :
    SweepMatchOff (actionSweepGuard lockR19 longGeometry longLocalSweeps)
      (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) longGeometry G := by
  intro p d h k hc
  simp only [actionSweepGuard,Bool.and_eq_true,decide_eq_true_eq,longLocalSweeps,Bool.or_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨hp,hd,hh,ho⟩,hs⟩,hk⟩:=hc
  rw [show heading (fun _=>0) p d=d by simp [heading,Nat.mod_eq_of_lt hd],
      show heading (fun _=>0) p h=h by simp [heading,Nat.mod_eq_of_lt hh],hsweep _ _ _ _ hk]
  exact longSweep_match_indexed19 hm hp hd hh ho (long_step_link hp hs) hk

set_option maxHeartbeats 0 in
theorem longRootLive_checked : (longRootCases inventory).all (fun r=>initialLiveCheck lockR19 r.1)=true := by native_decide
theorem longRootLive {r : Stock} {i : Nat} {rev : Bool} {s : State}
    (hr : r∈inventory) (hi : i<4) (hs : rootState r i rev=some s) : sourceLive lockR19 s :=
  initialLiveCheck_sound (List.all_eq_true.mp longRootLive_checked (s,rev) (longRootCases_mem hr hi hs))

theorem long_all_certified (ha : ∀ b,b<4→longSharedBatchAudit b=true)
    {r : Stock} {i : Nat} {rev : Bool} {s : State}
    (hr : r∈inventory) (hi : i<4) (hs : rootState r i rev=some s) :
    CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
  obtain ⟨b,hb,hm⟩:=longBatch_cover hr
  exact longSharedBatch_certified (ha b hb) hm hi hs

/-- Genuine long-lock local gadget theorem: in any exact protected chart,
the same actual input sequence is simulated both ways, with the same action
count, and every remote cell remains unchanged. No assumed target transition
or idealized automaton action is present. -/
theorem long_actual_frame_runs {A : ChartMove} {ts : Array Frame} {G : Geometry}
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
    (hcut : ∀ s t,related (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→
      LongLock.isCut s=Cut t) :
    (∀ {u k},Run longGeometry s rev LongLock.isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run longGeometry s rev LongLock.isCut (some u) k ∧
        moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) := by
  exact sentinelFrameRuns_live_certified hm.injective hroot
    (allDirectionMatchOff (lock_step_match19 hm hG)) (long_sweep_contract19 hm hsweep)
    hsz (long_all_certified ha hr hi hs) (longRootLive hr hi hs) hinit he hv hcut
end HyperbolicBugma.GuardGeometry
