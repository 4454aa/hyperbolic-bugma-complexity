import CompactNoWinAll
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.FrameRuns HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.DamageFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.WallPortNorm
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem compactNormalized_noWin {r : Seed} {rev : Bool} {s : State} (b : Nat)
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s)
    {v : FirstReturn.Vertex} {k d : Nat}
    (run : Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut v k)
    (hcu : v.any compactCut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false)
    {t : State} (ht : transition (normalizedCompactGeometry (b==1)) (v.getD (normalizedRoot b s)) d=.ok (some t)) :
    t.status=0∨t.status=2 := by
  cases hh:(b==1) with
  | false=>
    simp only [normalizedRoot,hh,Bool.false_eq_true,if_false] at run ht
    exact compact_normal_noWin hr hs run hcu hd hskip ht
  | true=>
    simp only [normalizedRoot,hh,if_true] at run ht
    change Run (mirrorGeometry (normGeometry compactGeometry)) (mirrorState s) rev compactCut v k at run
    change transition (mirrorGeometry (normGeometry compactGeometry)) (v.getD (mirrorState s)) d=.ok (some t) at ht
    have he : normGeometry mirroredCompactGeometry = mirrorGeometry (normGeometry compactGeometry) := mirrorGeometry_norm _
    rw [←he] at run ht
    exact compact_mirror_noWin hr hs run hcu hd hskip ht

/-- No winning action can occur strictly inside a genuine compact module
visit (including the distinguished cut root), even though the whole map
contains a remote finish enemy. The ordinary/mirrored complete audit and
actual arbitrary-n geometry contract are both discharged here. -/
theorem compactActual_noWin {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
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
      related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) s t→compactCut s=Cut t)
    {W : FirstReturn.Vertex} {k d : Nat} (hRun : Run g' Root rev Cut W k)
    (hcu : W.any Cut=false) (hd : d<4)
    (hskip : (W.isNone && d==(if rev then 0 else 2))=false)
    {T : State} (ht : transition g' (W.getD Root) d=.ok (some T)) :
    T.status=0∨T.status=2 := by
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
  obtain ⟨w,hlocal,hm⟩:=reflect_reachCut hc hstatus hbri hRun
  have hcl : w.any compactCut=false := (hc hlocal hm).trans hcu
  have hsk : (w.isNone && d==(if rev then 0 else 2))=false := by
    rw [isNone_rel hm]
    exact hskip
  obtain ⟨u,hu,hm'⟩:=result_right (hbri hlocal hm hcl hd hsk) ht
  have hsafe := compactNormalized_noWin b hr hseed hlocal hcl hd hsk hu
  rw [←hstatus u T hm']
  exact hsafe

end HyperbolicBugma.GlobalTransport
