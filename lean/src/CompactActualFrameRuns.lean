import GaugeFrameRunsLive
import CompactRootLive
import CompactSweepContract
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.DamageFrame HyperbolicBugma.PushFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def normalizedRoot (b : Nat) (s : State) := if b==1 then mirrorState s else s

theorem compact_actual_frame_bridge {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry} (hg' : g'.rows=(periodicAtlas n).rows)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      g'.sweep p d h k=some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h))
    {r : Seed} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hr : r∈seeds) (hseed : compactTwinRoot r rev=some s)
    (hroot : related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) (normalizedRoot b s) Root)
    (hsz : (normalizedCompactGeometry (b==1)).rows.size≤g'.rows.size)
    (ha : combinedAudit (normalizedCompactD (b==1)) (normalizedCompactQ (b==1)) compactR
      (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut=true)
    (hinit : Sentinel g' Root e eh v vh)
    (he : ¬imageRegion compactR (compactIndex n l b) e)
    (hv : ¬imageRegion compactR (compactIndex n l b) v) :
    Bridge (normalizedCompactGeometry (b==1)) g' (normalizedRoot b s) Root rev compactCut Cut
      (moduleRel compactR (compactIndex n l b) (compactOff n l b) Root) := by
  have hLive0 := compactRootLive hr hseed
  have hlive : sourceLive compactR (normalizedRoot b s) := by
    cases hh : (b==1) with
    | false=>simpa [normalizedRoot,hh] using hLive0.1
    | true=>simpa [normalizedRoot,hh] using hLive0.2
  intro w W k d hw hW hc hd hs
  exact sentinelFrameBridge_live (Cut:=Cut) (compactIndex_inj hb) hroot (compact_direction_contract hn hl hb hg')
    (compact_sweep_guard_contract hn hl hb hsweep) hsz ha hlive hinit he hv hw hW hc hd hs

theorem compact_actual_frame_runs {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry} (hg' : g'.rows=(periodicAtlas n).rows)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      g'.sweep p d h k=some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h))
    {r : Seed} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hr : r∈seeds) (hseed : compactTwinRoot r rev=some s)
    (hroot : related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) (normalizedRoot b s) Root)
    (hsz : (normalizedCompactGeometry (b==1)).rows.size≤g'.rows.size)
    (ha : combinedAudit (normalizedCompactD (b==1)) (normalizedCompactQ (b==1)) compactR
      (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut=true)
    (hinit : Sentinel g' Root e eh v vh)
    (he : ¬imageRegion compactR (compactIndex n l b) e)
    (hv : ¬imageRegion compactR (compactIndex n l b) v)
    (hcut : ∀ s t,related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) s t→compactCut s=Cut t) :
    (∀ {s' k},Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut (some s') k→
      ∃ t,Run g' Root rev Cut (some t) k ∧ moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s' t) ∧
    (∀ {t k},Run g' Root rev Cut (some t) k→
      ∃ s',Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut (some s') k ∧
        moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s' t) := by
  have hbri : Bridge (normalizedCompactGeometry (b==1)) g' (normalizedRoot b s) Root rev compactCut Cut
      (moduleRel compactR (compactIndex n l b) (compactOff n l b) Root) := by
    intro w W k d hw hW hc hd hs
    exact compact_actual_frame_bridge (Cut:=Cut) hn hl hb hg' hsweep hr hseed hroot hsz ha hinit he hv hw hW hc hd hs
  have hcut' : ∀ s t,moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s t→compactCut s=Cut t :=
    fun s t h=>hcut s t h.1
  have hstatus : ∀ s t,moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some hcut' hstatus hbri h,fun h=>reflect_some hcut' hstatus hbri h⟩
end HyperbolicBugma.GlobalTransport
