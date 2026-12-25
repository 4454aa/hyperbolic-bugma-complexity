import FirstLockClassify
import CompactActualNoWin
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
set_option maxHeartbeats 1000000

theorem TimerCutData.noWin {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {v : FirstReturn.Vertex} {k i : Nat} {t : Game.State}
    (hRun : CrossingTheorems.Run (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) v k)
    (hcu : v.any (globalLiveCut n)=false) (hi : i<4)
    (hs : (v.isNone && i==(if d.rev then 0 else 2))=false)
    (ht : transition (timerInitialGeometry n) (v.getD d.phys) i=.ok (some t)) :
    t.status≠1 := by
  have hg:=d.goalOutside hn
  have hh:=compactActual_noWin (Cut:=globalLiveCut n) hn d.hl d.hb (g':=timerInitialGeometry n) rfl
    (timer_short_geometry_sweep n) d.seed_mem d.hroot (d.related hn) (timer_geometry_size (b:=d.b) hn)
    d.sentinel hg.1 hg.2 (fun _ _ hp hrel=>compact_global_cut_match hn d.hl d.hb hp hrel) hRun hcu hi hs ht
  omega

theorem TimerCutData.first_project_or_outer {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {t : Game.State} {k : Nat}
    (P : First (usefulAction (timerInitialGeometry n)) (globalCut n) d.phys t k) :
    (∃ D : TimerCutData n,t=D.phys ∧ ∃ m,WPath (@RecursivePhysical.Edge n) d.abs D.abs m ∧ m≤k) ∨
    outerVisit (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) t k := by
  have H:=classify_first_visit (g:=timerInitialGeometry n) (root:=d.phys) (rev:=d.rev)
    (cut:=globalLiveCut n) (fun r hc hi hs ht=>d.noWin hn r hc hi hs ht) P
  rcases H with ⟨hr,hc⟩|ho
  · exact Or.inl (d.actual_return_project hn hr hc)
  · exact Or.inr ho

end HyperbolicBugma.GlobalTransport
