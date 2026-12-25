import GaugeSourceLive
import GaugeCertifiedRuns
import CompactRootLive
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.FinishFrame
open HyperbolicBugma.OutsideTransition HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.LockCheck HyperbolicBugma.MirrorTemplate

theorem finishRead_player {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    (hc : finishReadD D R g s=true) : R s.player=true := by
  simp only [finishReadD,directionTopScanCheck,Bool.and_eq_true] at hc
  exact hc.1.1.1.1

theorem settled_playerRegion {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s z : State}
    (hc : finishReadD D R g s=true) (he : finish g s=z) (hs : z.status=0) : R z.player=true := by
  have hi:=finish_live_identity (finishReadD_ready_local hc) (by rwa [he])
  rw [hi.1] at he
  subst z
  exact finishRead_player hc

theorem afterPush_playerRegion {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s z : State}
    (hc : tailReadD D Q R g p h q td d stack s=true)
    (hno : enemy s.cells[q]!.id=false)
    (he : afterPush g p h q td d stack s=.ok (some z)) (hs : z.status=0) : R z.player=true := by
  unfold tailReadD at hc
  unfold afterPush at he
  simp only [hno,Bool.false_eq_true,if_false] at hc he
  by_cases hz : s.cells[q]!.id==0
  · simp only [hz,if_true] at hc he
    let nh:=(td+4-d)%4
    let t:=afterMove p q nh s
    by_cases hd : d==0
    · simp only [hd,if_true] at hc he
      change Except.ok (some (finish g t))=Except.ok (some z) at he
      injection he with he
      injection he with he
      exact settled_playerRegion hc he hs
    · have hd' : (d==0)=false := by simpa using hd
      simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc he
      let k:=carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],t⟩
      change (do let r ← k; return some (finish g r.snd))=.ok (some z) at he
      cases hk : k with
      | error e=>simp [hk,bind,Except.bind] at he
      | ok r=>
        simp [hk,bind,Except.bind,Pure.pure,Except.pure] at he
        have hc' := hc.2
        have hk' : carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],t⟩=.ok r := hk
        change (match carryLoop g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],t⟩ with | .error _=>false | .ok v=>finishReadD D R g v.snd)=true at hc'
        rw [hk'] at hc'
        exact settled_playerRegion hc' he hs
  · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
    simp [hz',Pure.pure,Except.pure] at he

theorem step_playerRegion {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {s z : State} {d : Nat}
    (hstatus : s.status=0) (hd : d<4)
    (hc : actionReadsD D Q R g s d=true) (hn : actionNoEnemyB R g s d=true)
    (he : transition g s d=.ok (some z)) (hs : z.status=0) : R z.player=true := by
  rw [transition_mod] at he
  simp only [transitionMod,actionReadsD,hstatus,bne_self_eq_false,Bool.false_or,show ¬d≥4 by omega,
    decide_false,Bool.false_eq_true,if_false,Bool.and_eq_true] at he hc
  cases hq : step g s.player ((s.cells[s.player]!.h+d)%4) with
  | none=>simp [hq] at he
  | some w=>
    rcases w with ⟨q,td⟩
    simp only [hq,Bool.and_eq_true] at he hc
    cases ha : beginPush g s q td with
    | none=>simp [ha] at he
    | some a=>
      have hread : tailReadD D Q R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a=true := by simpa [ha] using hc.2.2
      exact afterPush_playerRegion hread (actionNoEnemyB_tail hstatus hd hn hq ha).1 (by simpa [ha] using he) hs

/-- Includes every actual terminal cut of a local run. -/
theorem sourceRun_playerRegion_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (ha : CertifiedActions D Q R g root rev cut) (hroot : sourceLive R root)
    (hp : R root.player=true) {v : FirstReturn.Vertex} {n : Nat} (hr : Run g root rev cut v n) :
    R (v.getD root).player=true := by
  induction hr with
  | nil=>exact hp
  | snoc hr hc hd hskip he hs ih=>
    obtain ⟨hread,_,hno⟩:=ha hr hc hd hskip
    exact step_playerRegion (sourceRun_live_certified ha hroot hr).1 hd hread hno he hs

set_option maxHeartbeats 0
set_option maxRecDepth 10000
def compactRootPlayerCheck (r : Seed) (rev : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some s=>compactR s.player && compactR (mirrorState s).player

theorem compactRootPlayer_checked : seeds.all (fun r=>compactRootPlayerCheck r false && compactRootPlayerCheck r true)=true := by native_decide

theorem compactRootPlayer {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s) :
    compactR s.player=true ∧ compactR (mirrorState s).player=true := by
  have hh:=List.all_eq_true.mp compactRootPlayer_checked r hr
  simp only [Bool.and_eq_true] at hh
  have hc : compactRootPlayerCheck r rev=true := by cases rev <;> simp_all
  simpa only [compactRootPlayerCheck,hs,Bool.and_eq_true] using hc
end HyperbolicBugma.ReadAudit
