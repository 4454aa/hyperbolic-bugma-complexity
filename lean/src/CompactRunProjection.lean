import GlobalCut
import CutReturnComposition
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns HyperbolicBugma.WallPortNorm
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem normalizedRoot_invol (b : Nat) (s : Game.State) :
    normalizedRoot b (normalizedRoot b s)=s := by
  cases hb:(b==1)<;>simp [normalizedRoot,hb,mirrorState_involutive]

theorem normalizedRoot_cutIndex (b : Nat) (s : Game.State) :
    cutIndex (normalizedRoot b s)=cutIndex s := by
  cases hb:(b==1)<;>simp [normalizedRoot,hb,mirrorState,cutIndex]

theorem compact_normalized_run_iff {r : Seed} {rev : Bool} {s t : Game.State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s) (b k : Nat) :
    CrossingTheorems.Run compactGeometry s rev compactCut (some t) k ↔
    CrossingTheorems.Run (normalizedCompactGeometry (b==1)) (normalizedRoot b s) rev compactCut
      (some (normalizedRoot b t)) k := by
  cases hb:(b==1)
  · simpa [normalizedCompactGeometry,normalizedRoot,hb] using
      (run_norm_iff (g:=compactGeometry) (root:=s) (cut:=compactCut) (rev:=rev) (v:=some t) (n:=k)).symm
  · simp only [normalizedCompactGeometry,normalizedRoot,hb,if_true]
    rw [←mirrorGeometry_norm compactGeometry]
    change CrossingTheorems.Run compactGeometry s rev compactCut (some t) k ↔
      CrossingTheorems.Run (normGeometry mirroredCompactGeometry) (mirrorState s) rev compactCut (mirrorVertex (some t)) k
    exact (run_norm_iff (g:=compactGeometry) (root:=s) (cut:=compactCut) (rev:=rev) (v:=some t) (n:=k)).symm.trans
      (compactPair_all_run_iff compactStrictAll hr hs)

theorem TimerCutData.actual_return_project {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {t : Game.State} {k : Nat}
    (hRun : CrossingTheorems.Run (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) (some t) k)
    (hcut : globalLiveCut n t=true) :
    ∃ D : TimerCutData n,t=D.phys ∧ ∃ m,WPath (@RecursivePhysical.Edge n) d.abs D.abs m ∧ m≤k := by
  obtain ⟨s,hs,hm⟩:=(d.all_runs hn).2 hRun
  obtain ⟨hlive,hp⟩:=compactNormalizedLive d.seed_mem d.hroot d.b
  have hp' := sourceRun_playerRegion_certified (compactCertified d.seed_mem d.hroot d.b) hlive hp hs
  have hcut' : compactCut s=true :=
    (compact_global_cut_match hn d.hl d.hb hp' hm.1).trans hcut
  obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp hcut'
  let s0:=normalizedRoot d.b s
  have he : normalizedRoot d.b s0=s := normalizedRoot_invol d.b s
  have horig : CrossingTheorems.Run compactGeometry d.root d.rev compactCut (some s0) k := by
    apply (compact_normalized_run_iff d.seed_mem d.hroot d.b k).mpr
    rw [he];exact hs
  have hj0 : cutIndex s0=some j := by rw [normalizedRoot_cutIndex];exact hj
  have hm0 : moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b) d.phys (normalizedRoot d.b s0) t := by
    rw [he];exact hm
  cases hrev:d.rev
  · exact timer_forward_return hn d hrev (by simpa [hrev] using horig) hj0 hm0
  · have heq:=timer_reverse_return hn d hrev (by simpa [hrev] using horig) hj0 hm0
    exact ⟨d,heq,0,WPath.nil _,by omega⟩

end HyperbolicBugma.GlobalTransport
