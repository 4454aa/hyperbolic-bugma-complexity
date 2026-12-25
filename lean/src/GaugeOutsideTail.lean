import GaugeOutsideLoop
import GaugeReady
import GaugeTail
import CompactNoEnemyAudit
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep HyperbolicBugma.RemoteSettlement

def regionNoEnemy (R : Nat→Bool) (s : State) : Prop := ∀ q,R q=true→enemy s.cells[q]!.id=false

/-- This precise local invariant is needed only before the actual settlement,
not on arbitrary states or on unreachable partial sweep proposals. -/
def tailNoEnemy (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Prop :=
  enemy s.cells[q]!.id=false ∧
  if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let s':=afterMove p q nh s
    if d==0 then regionNoEnemy R s'
    else
      let ks:=List.range' 0 stack.length
      ∀ a,carryLoop g p ((h+d)%4) h d stack (ray g q nh) ks ⟨[],s'⟩=.ok a→regionNoEnemy R a.snd
  else True


theorem tailNoEnemyB_sound {R : Nat→Bool} {g : Geometry} {p h q td d : Nat}
    {stack : List (Nat×Nat×Nat)} {s : State}
    (hc : tailNoEnemyB R g p h q td d stack s=true) :
    tailNoEnemy R g p h q td d stack s := by
  simp only [tailNoEnemyB,Bool.and_eq_true,Bool.not_eq_true] at hc
  refine ⟨by simpa using hc.1,?_⟩
  by_cases hz : s.cells[q]!.id==0
  · simp only [hz,if_true] at hc ⊢
    by_cases hd : d==0
    · simp only [hd,if_true] at hc ⊢
      exact regionNoEnemyB_sound hc.2
    · have hd' : (d==0)=false := by simpa using hd
      simp only [hd',Bool.false_eq_true,if_false] at hc ⊢
      intro a ha
      exact regionNoEnemyB_sound (by simpa [ha] using hc.2)
  · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
    simp [hz']

theorem actionNoEnemyB_tail {R : Nat→Bool} {g : Geometry} {s : State} {d q td : Nat} {a : State}
    (hstatus : s.status=0) (hd : d<4)
    (hc : actionNoEnemyB R g s d=true)
    (hs : step g s.player ((s.cells[s.player]!.h+d)%4)=some (q,td))
    (ha : beginPush g s q td=some a) :
    tailNoEnemy R g s.player s.cells[s.player]!.h q td d (scan g s s.player) a := by
  exact tailNoEnemyB_sound (by simpa [actionNoEnemyB,hstatus,show ¬d≥4 by omega,hs,ha] using hc)

theorem afterMove_outside {R : Nat→Bool} {f : Nat→Nat} {t : State} {p q nh : Nat}
    (hp : R p=true) (hq : R q=true) :
    Outside (imageRegion R f) t (afterMove (f p) (f q) nh t) :=
  OutsideBasic.trans (clear_preserves (image_mem hp))
    (OutsideBasic.trans (write_preserves (image_mem hq)) (player_update _ _ _))

/-- Real target writes in the actual after-push tail never touch the
remote sentinel, and source local no-enemy at settlement implies
the target's global FinishReady. -/
theorem tailFinishTarget_ready {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t t0 : State} {e eh v vh : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hsz : g.rows.size≤g'.rows.size)
    (hm : related (fun q=>R q=true) f off s t)
    (hp : R p=true) (hq : R q=true)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (hax : axialTailCheck g p h q td d stack s=true)
    (hc : tailReadD D Q R g p h q td d stack s=true)
    (hno : tailNoEnemy R g p h q td d stack s)
    (hSweep : ∀ k,Q p ((h+d)%4) h (k+1)=true →
      g'.sweep (f p) ((heading off p h+d)%4) (heading off p h) (k+1)=
        (g.sweep p ((h+d)%4) h (k+1)).map (List.map (mapEvent f off)))
    (hinit : Sentinel g' t0 e eh v vh) (he : ¬imageRegion R f e) (hv : ¬imageRegion R f v)
    (hout : Outside (imageRegion R f) t0 t) :
    tailFinishTargetOff f off g' p h q td d stack s t := by
  unfold tailNoEnemy at hno
  unfold tailFinishTargetOff
  unfold tailReadD at hc
  simp only [hno.1,Bool.false_eq_true,if_false] at hc ⊢
  by_cases hz : s.cells[q]!.id==0
  · simp only [hz,if_true] at hno hc ⊢
    let nh:=(td+4-d)%4
    let s':=afterMove p q nh s
    let t':=afterMove (f p) (f q) (heading off q nh) t
    have hinj : injectOn (fun q=>R q=true) f := fun _ _ he=>hf _ _ he
    have hnew:=related_write (related_clear hm hinj hp) hinj (id:=1) (h:=nh) hq
    have hrel : related (fun q=>R q=true) f off s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
    have hout' : Outside (imageRegion R f) t0 t' :=
      OutsideBasic.trans hout (afterMove_outside hp hq)
    by_cases hd : d==0
    · simp only [hd,if_true] at hno hc ⊢
      exact ready_outside hinit he hv hout' hrel hno.2
    · have hd' : (d==0)=false := by simpa using hd
      simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hno hc ⊢
      let ks:=List.range' 0 stack.length
      let r : CarryAcc:=⟨[],s'⟩
      let u : CarryAcc:=⟨[],t'⟩
      have hcar : carryAccRel (fun q=>R q=true) f off r u := ⟨hrel,rfl⟩
      have hk : ∀ k∈ks,k<stack.length := by intro k hk; simpa [ks,List.mem_range'] using hk
      have htargets : ∀ k∈ks,(ray g' (f q) (heading off q nh))[k]?=
          ((ray g q nh)[k]?).map (fun (b,bh)=>(f b,heading off b bh)) := by
        intro k hki
        exact rayPrefix_getOff hstep hc.1.1.1 (Nat.le_trans hc.1.1.1 hsz) (hk k hki) hc.1.1.2
      have hax' : d=2→axialLoopCheck g p ((h+d)%4) h d stack (ray g q nh) ks r=true := by
        intro he
        simpa [axialTailCheck,he,show s.cells[q]!.id=0 from beq_iff_eq.mp hz,nh,ks,r,s'] using hax
      have hcarry:=carryLocal_checkedOff hf hstep hsz hcar hk hstack htargets (fun k _ hq=>hSweep k hq) hax' hc.1.2
      intro b hb
      have hloop:=carryLoop_local hcar hcarry
      rw [hb] at hloop
      have hconfinement:=carryLoopOutside_checkedOff hf hstep hsz hcar hk hstack htargets (fun k _ hq=>hSweep k hq)
        hax' hc.1.2 b hb
      have hout'' := OutsideBasic.trans hout' hconfinement.1
      cases ha : carryLoop g p ((h+d)%4) h d stack (ray g q nh) ks r with
      | error e=>simp [ha,carryResultRel] at hloop
      | ok a=>
        have ha' : carryAccRel (fun q=>R q=true) f off a b := by simpa [ha,carryResultRel] using hloop
        exact ready_outside hinit he hv hout'' ha'.1 (hno.2 a ha)
  · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
    simp [hz']
end HyperbolicBugma.ReadAudit
