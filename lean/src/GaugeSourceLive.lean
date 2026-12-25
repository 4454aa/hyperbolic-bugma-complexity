import GaugeOutsideTail
import CompactCombinedDefs
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.FinishFrame
open HyperbolicBugma.OutsideTransition HyperbolicBugma.CrossingTheorems

def sourceLive (R : Nat→Bool) (s : State) : Prop :=
  s.status=0 ∧ s.cells[s.player]!.id=1 ∧ regionNoEnemy R s

theorem finish_live_identity {g : Geometry} {s : State}
    (h : FinishReady g s) (hs : (finish g s).status=0) :
    finish g s=s ∧ s.cells[s.player]!.id=1 := by
  rw [finish_supported g s h.1] at hs ⊢
  by_cases hp : s.cells[s.player]!.id=1
  · simp only [hp,bne_self_eq_false,Bool.false_eq_true,if_false] at hs ⊢
    split at hs
    · simp at hs
    · rename_i hscan
      simp only [hscan,if_false] at ⊢
      split at hs
      · simp at hs
      · rename_i hcount
        simp only [hcount,if_false]
        exact ⟨rfl,trivial⟩
  · have hp' : (s.cells[s.player]!.id != 1)=true := bne_iff_ne.mpr hp
    simp [hp'] at hs

theorem finishReadD_ready_local {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    (hc : finishReadD D R g s=true) : FinishReady g s := by
  simp only [finishReadD,Bool.and_eq_true] at hc
  apply ready_checked (R:=R)
  simp [finishReadStrong,directionTopScan_old hc.1.1,hc.1.2,hc.2]

theorem settled_sourceLive {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s z : State}
    (hc : finishReadD D R g s=true) (hn : regionNoEnemy R s)
    (he : finish g s=z) (hs : z.status=0) : sourceLive R z := by
  have hi:=finish_live_identity (finishReadD_ready_local hc) (by rwa [he])
  rw [hi.1] at he
  subst z
  exact ⟨hs,hi.2,hn⟩

theorem afterPush_sourceLive {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s z : State}
    (hc : tailReadD D Q R g p h q td d stack s=true)
    (hn : tailNoEnemy R g p h q td d stack s)
    (he : afterPush g p h q td d stack s=.ok (some z)) (hs : z.status=0) : sourceLive R z := by
  unfold tailNoEnemy at hn
  unfold tailReadD at hc
  unfold afterPush at he
  simp only [hn.1,Bool.false_eq_true,if_false] at hc he
  by_cases hz : s.cells[q]!.id==0
  · simp only [hz,if_true] at hc hn he
    let nh:=(td+4-d)%4
    let t:=afterMove p q nh s
    by_cases hd : d==0
    · simp only [hd,if_true] at hc hn he
      change Except.ok (some (finish g t))=Except.ok (some z) at he
      injection he with he
      injection he with he
      exact settled_sourceLive hc hn.2 he hs
    · have hd' : (d==0)=false := by simpa using hd
      simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc hn he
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
        exact settled_sourceLive hc' (hn.2 r hk) he hs
  · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
    simp [hz',Pure.pure,Except.pure] at he

theorem step_sourceLive {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {s z : State} {d : Nat}
    (hstatus : s.status=0) (hd : d<4)
    (hc : actionReadsD D Q R g s d=true) (hn : actionNoEnemyB R g s d=true)
    (he : transition g s d=.ok (some z)) (hs : z.status=0) : sourceLive R z := by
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
      exact afterPush_sourceLive hread (actionNoEnemyB_tail hstatus hd hn hq ha) (by simpa [ha] using he) hs

/-- Every live state in the complete normalized local first-return
closure satisfies player definition and the enemy-free active region.
Only the initial root property is needed; no additional native audit. -/
theorem sourceRun_live {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (ha : combinedAudit D Q R g root rev cut=true) (hroot : sourceLive R root)
    {v : FirstReturn.Vertex} {n : Nat} (hr : Run g root rev cut v n) :
    sourceLive R (v.getD root) := by
  induction hr with
  | nil=>exact hroot
  | snoc hr hc hd hskip he hs ih=>
    obtain ⟨hread,_,hno⟩:=combined_action ha hr hc hd hskip
    exact step_sourceLive ih.1 hd hread hno he hs
end HyperbolicBugma.ReadAudit
