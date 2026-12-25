import CompactPairBatch0
import CompactPairBatch1
import CompactPairBatch2
import CompactPairBatch3
import CompactCertifiedFrameRuns
import GaugeReachCut
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.DamageFrame HyperbolicBugma.PushFrame

theorem compactStrictAll (i : Nat) (hi : i<4) : compactPairBatchAudit i=true := by
  have hh : i=0∨i=1∨i=2∨i=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · exact compactPairBatch0_verified
  · exact compactPairBatch1_verified
  · exact compactPairBatch2_verified
  · exact compactPairBatch3_verified

theorem compactCertified {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s) (b : Nat) :
    CertifiedActions (normalizedCompactD (b==1)) (normalizedCompactQ (b==1)) compactR
      (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut := by
  intro v n d hrun hcut hd hskip
  exact compactPair_all_certified compactStrictAll hr hs b hrun hcut hd hskip

theorem compactNormalizedLive {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s) (b : Nat) :
    sourceLive compactR (normalizedRoot b s) ∧ compactR (normalizedRoot b s).player=true := by
  have hL:=compactRootLive hr hs
  have hP:=compactRootPlayer hr hs
  cases h:(b==1) with
  | false=>simpa [normalizedRoot,h] using And.intro hL.1 hP.1
  | true=>simpa [normalizedRoot,h] using And.intro hL.2 hP.2

theorem compactActualAll {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {g' : Geometry} (hg' : g'.rows=(periodicAtlas n).rows)
    (hsweep : ∀ p d h k,k=1∨k=2 →
      g'.sweep p d h k=some (LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2) p d h))
    {r : Seed} {rev : Bool} {s Root : State} {e eh v vh : Nat} {Cut : State→Bool}
    (hr : r∈seeds) (hseed : compactTwinRoot r rev=some s)
    (hroot : related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) (normalizedRoot b s) Root)
    (hsz : (normalizedCompactGeometry (b==1)).rows.size≤g'.rows.size)
    (hinit : Sentinel g' Root e eh v vh)
    (he : ¬imageRegion compactR (compactIndex n l b) e)
    (hv : ¬imageRegion compactR (compactIndex n l b) v)
    (hcut : ∀ s t, compactR s.player=true →
      related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) s t→compactCut s=Cut t) :
    (∀ {s' k},Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut (some s') k→
      ∃ t,Run g' Root rev Cut (some t) k ∧ moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s' t) ∧
    (∀ {t k},Run g' Root rev Cut (some t) k→
      ∃ s',Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut (some s') k ∧
        moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s' t) := by
  have ha : CertifiedActions (normalizedCompactD (b==1)) (normalizedCompactQ (b==1)) compactR
      (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut := by
    intro w k d hw hc hd hs
    exact compactCertified hr hseed b hw hc hd hs
  obtain ⟨hL,hP⟩:=compactNormalizedLive hr hseed b
  have hbri : Bridge (normalizedCompactGeometry (b==1)) g' (normalizedRoot b s) Root rev compactCut Cut
      (moduleRel compactR (compactIndex n l b) (compactOff n l b) Root) := by
    intro w W k d hw hW hc hd hs
    exact compact_actual_frame_bridge_certified (Cut:=Cut) hn hl hb hg' hsweep hr hseed hroot hsz ha hinit he hv hw hW hc hd hs
  have hc : ReachCut (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut Cut
      (moduleRel compactR (compactIndex n l b) (compactOff n l b) Root) := by
    intro w W k hw hW
    exact certifiedReachCut ha hL hP hcut hw hW
  have hstatus : ∀ s t,moduleRel compactR (compactIndex n l b) (compactOff n l b) Root s t→s.status=t.status :=
    fun _ _ h=>moduleRel_status h
  exact ⟨fun h=>lift_some_reachCut hc hstatus hbri h,fun h=>reflect_some_reachCut hc hstatus hbri h⟩

end HyperbolicBugma.GlobalTransport
