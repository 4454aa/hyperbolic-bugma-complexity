import GuardedCarryLoopLocal
import GuardedRaySound
import GuardedFinish
import GuardedStack
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.FinishFrame HyperbolicBugma.OutsideTransition

def FinishReady (g : Geometry) (s : State) : Prop :=
  allSupported g s (allIndices s) ∧ ∃ q∈allIndices s,enemy s.cells[q]!.id=true

def finishReadStrong (R : Nat→Bool) (g : Geometry) (s : State) : Bool :=
  topScanCheck R g s s.player && finishCheck R g s &&
  (allIndices s).any (fun q=>enemy s.cells[q]!.id)

theorem ready_checked {R : Nat→Bool} {g : Geometry} {s : State}
    (hc : finishReadStrong R g s=true) : FinishReady g s := by
  simp only [finishReadStrong,Bool.and_eq_true] at hc
  refine ⟨?_,List.any_eq_true.mp hc.2⟩
  intro q hq he
  have h:=hc.1.2
  simp only [finishCheck,Bool.and_eq_true] at h
  have hq' := List.all_eq_true.mp h.2 q hq
  simpa [he] using hq'

theorem finishRead_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    (hf : ∀ x y,f x=f y→x=y)
    (hsz : g.rows.size≤g'.rows.size)
    (hc : finishReadStrong R g s=true) (ht : FinishReady g' t) :
    related (fun q=>R q=true) f (fun _=>0) (finish g s) (finish g' t) := by
  have h:=ready_checked hc
  have hsc : topScanCheck R g s s.player=true := by
    simp only [finishReadStrong,Bool.and_eq_true] at hc
    exact hc.1.1
  exact finish_checked hm hstep hf hsz hsc h.1 ht.1 h.2 ht.2

theorem damage_keeps_player (g : Geometry) (s : State) (p : Nat) :
    (damage g s p).player=s.player := by
  unfold damage
  cases hs : (scan g s p).head? with
  | none=>simp [hs]
  | some z=>
    rcases z with ⟨q,h,id⟩
    cases hh : (scan g s p).getLast? with
    | none=>simp [hs,hh]
    | some v=>
      rcases v with ⟨r,th,j⟩
      simp only [hs,hh]
      split
      · rfl
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl

/-- Exact source reads of the branch executed after the first push.
    The successful intermediate carry sweep also checks the scan used to
    decide whether the remaining heart train should stop. -/
def tailReadStrong (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  if enemy s.cells[q]!.id then
    let t:=damage g s q
    topScanCheck R g s q &&
      if s.cells[q]!.id==11 then topScanCheck R g t p && finishReadStrong R g (damage g t p)
      else finishReadStrong R g t
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t:=afterMove p q nh s
    if d==0 then finishReadStrong R g t
    else
      let targets:=ray g q nh
      let ks:=List.range' 0 stack.length
      let r : CarryAcc := ⟨[],t⟩
      decide (stack.length≤g.rows.size) &&
      rayPrefixCheck R g stack.length q nh &&
      carryReadStrong R g p ((h+d)%4) h d stack targets ks r &&
      match carryLoop g p ((h+d)%4) h d stack targets ks r with
      | .error _=>false
      | .ok v=>finishReadStrong R g v.snd
  else true

/-- Only the global settlement invariant on the actually reached target
    board remains a hypothesis. This does not presume any local dynamics
    on arbitrary related states. -/
def tailFinishTarget (f : Nat→Nat) (g' : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s t : State) : Prop :=
  if enemy s.cells[q]!.id then
    let b:=damage g' t (f q)
    if s.cells[q]!.id==11 then FinishReady g' (damage g' b (f p))
    else FinishReady g' b
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t':=afterMove (f p) (f q) (heading (fun _=>0) q nh) t
    if d==0 then FinishReady g' t'
    else
      let stack':=relabelHearts f (heading (fun _=>0)) stack
      let targets':=ray g' (f q) (heading (fun _=>0) q nh)
      let ks:=List.range' 0 stack.length
      let r : CarryAcc:=⟨[],t'⟩
      ∀ u,carryLoop g' (f p) ((heading (fun _=>0) p h+d)%4) (heading (fun _=>0) p h) d stack' targets' ks r=.ok u→
        FinishReady g' u.snd
  else True

/-- Only sweep coordinates which the source actually reads are required.
    No geometry condition is imposed for the damage branch, straight
    advance, axial return, or skipped carrier iterations. -/
def tailSweepMatch (f : Nat→Nat) (g g' : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Prop :=
  if enemy s.cells[q]!.id then True
  else if s.cells[q]!.id==0 then
    if d==0 then True
    else
      let nh:=(td+4-d)%4
      let t:=afterMove p q nh s
      let ks:=List.range' 0 stack.length
      sweepReadMatch f g g' p (f p) ((h+d)%4) ((heading (fun _=>0) p h+d)%4)
        h (heading (fun _=>0) p h) d stack (ray g q nh) ks ⟨[],t⟩
  else True

theorem tail_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    (hsz : g.rows.size≤g'.rows.size)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hp : R p=true) (hq : R q=true) (hplayer : s.player=p)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (hc : tailReadStrong R g p h q td d stack s=true)
    (ht : tailFinishTarget f g' p h q td d stack s t)
    (hSweep : tailSweepMatch f g g' p h q td d stack s) :
    TailLocal (fun q=>R q=true) f (fun _=>0) g g' p h q td d stack s t := by
  unfold tailReadStrong at hc
  unfold tailFinishTarget at ht
  unfold tailSweepMatch at hSweep
  unfold TailLocal
  by_cases hen : enemy s.cells[q]!.id=true
  · simp only [hen,if_true,Bool.and_eq_true] at hc ht ⊢
    have hsr : R s.player=true := by rw [hplayer]; exact hp
    have hda:=damage_checked hm hstep hf hc.1 hsz hsr
    refine ⟨hda,?_⟩
    by_cases hid : s.cells[q]!.id==11
    · simp only [hid,if_true,Bool.and_eq_true] at hc ht ⊢
      have hpr : R (damage g s q).player=true := by rw [damage_keeps_player]; exact hsr
      have hdb:=damage_checked hda hstep hf hc.2.1 hsz hpr
      exact ⟨hdb,finishRead_checked hdb hstep hf hsz hc.2.2 ht⟩
    · have hid' : (s.cells[q]!.id==11)=false := by simpa using hid
      simp only [hid',Bool.false_eq_true,if_false] at hc ht ⊢
      exact finishRead_checked hda hstep hf hsz hc.2 ht
  · have heF : enemy s.cells[q]!.id=false := by cases h : enemy s.cells[q]!.id <;> simp_all
    simp only [heF,Bool.false_eq_true,if_false] at hc ht hSweep ⊢
    by_cases hz : s.cells[q]!.id==0
    · simp only [hz,if_true] at hc ht hSweep ⊢
      let nh:=(td+4-d)%4
      let s':=afterMove p q nh s
      let t':=afterMove (f p) (f q) (heading (fun _=>0) q nh) t
      have hinj : injectOn (fun q=>R q=true) f := fun _ _ he=>hf _ _ he
      have hnew := related_write (related_clear hm hinj hp) hinj (id:=1) (h:=nh) hq
      have hrel : related (fun q=>R q=true) f (fun _=>0) s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
      by_cases hd : d==0
      · simp only [hd,if_true] at hc ht ⊢
        exact finishRead_checked hrel hstep hf hsz hc ht
      · have hd' : (d==0)=false := by simpa using hd
        simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc ht hSweep ⊢
        let ks:=List.range' 0 stack.length
        let r : CarryAcc:=⟨[],s'⟩
        let u : CarryAcc:=⟨[],t'⟩
        have hcar : carryAccRel (fun q=>R q=true) f (fun _=>0) r u := ⟨hrel,rfl⟩
        have hk : ∀ k∈ks,k<stack.length := by intro k hk; simpa [ks,List.mem_range'] using hk
        have hnh : heading (fun _=>0) q nh=nh := by
          have hn : nh<4 := by unfold nh; omega
          simp [heading,Nat.mod_eq_of_lt hn]
        have htargets : ∀ k∈ks,(ray g' (f q) (heading (fun _=>0) q nh))[k]?=
            ((ray g q nh)[k]?).map (fun (b,bh)=>(f b,heading (fun _=>0) b bh)) := by
          intro k hki
          rw [hnh]
          exact rayPrefix_get_heading hstep hc.1.1.1 (Nat.le_trans hc.1.1.1 hsz) (hk k hki) hc.1.1.2
        have hcarry := carryLocal_consumed hf hstep hsz hcar hk hstack htargets hSweep hc.1.2
        refine ⟨hcarry,?_⟩
        intro a b ha hb
        have hloop := carryLoop_local hcar hcarry
        rw [ha,hb] at hloop
        have hfinish : finishReadStrong R g a.snd=true := by simpa [ha] using hc.2
        exact finishRead_checked hloop.1 hstep hf hsz hfinish (ht b hb)
    · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
      simp [hz']

end HyperbolicBugma.ReadAudit
