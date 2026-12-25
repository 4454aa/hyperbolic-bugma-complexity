import GaugeOutsideTail
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.OutsideSweep

theorem tailOutside_final {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hsz : g.rows.size≤g'.rows.size) (hm : related (fun q=>R q=true) f off s t)
    (hp : R p=true) (hq : R q=true) (hd4 : d<4) (htd4 : td<4)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (hax : axialTailCheck g p h q td d stack s=true)
    (hc : tailReadD D Q R g p h q td d stack s=true)
    (hno : enemy s.cells[q]!.id=false)
    (ht : tailFinishTargetOff f off g' p h q td d stack s t)
    (hSweep : ∀ k,Q p ((h+d)%4) h (k+1)=true →
      g'.sweep (f p) ((heading off p h+d)%4) (heading off p h) (k+1)=
        (g.sweep p ((h+d)%4) h (k+1)).map (List.map (mapEvent f off)))
    {z : State} (hzout : afterPush g' (f p) (heading off p h) (f q) (heading off q td) d
       (relabelHearts f (heading off) stack) t=.ok (some z)) :
    Outside (imageRegion R f) t z := by
  have hid:=related_id hm hq
  have hhead : (heading off q td+4-d)%4=heading off q ((td+4-d)%4) := by unfold heading; omega
  unfold afterPush at hzout
  rw [hid] at hzout
  unfold tailFinishTargetOff at ht
  unfold tailReadD at hc
  simp only [hno,Bool.false_eq_true,if_false] at hzout ht hc
  by_cases hz : s.cells[q]!.id==0
  · simp only [hz,if_true,hhead] at hzout ht hc
    let nh:=(td+4-d)%4
    let s':=afterMove p q nh s
    let t':=afterMove (f p) (f q) (heading off q nh) t
    have hinj : injectOn (fun q=>R q=true) f := fun _ _ he=>hf _ _ he
    have hnew:=related_write (related_clear hm hinj hp) hinj (id:=1) (h:=nh) hq
    have hrel : related (fun q=>R q=true) f off s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
    have hout : Outside (imageRegion R f) t t' := afterMove_outside hp hq
    by_cases hd : d==0
    · simp only [hd,if_true] at hzout ht hc
      change Except.ok (some (finish g' t'))=Except.ok (some z) at hzout
      injection hzout with hzout
      injection hzout with hzout
      subst z
      exact OutsideBasic.trans hout (finish_preserves ht.1 (image_mem hq))
    · have hd' : (d==0)=false := by simpa using hd
      simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hzout ht hc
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
      rw [show (relabelHearts f (heading off) stack).length=stack.length by simp [relabelHearts]] at hzout
      let tgt:=carryLoop g' (f p) ((heading off p h+d)%4) (heading off p h) d
          (relabelHearts f (heading off) stack) (ray g' (f q) (heading off q nh)) ks u
      change (do let b ← tgt; return some (finish g' b.snd))=.ok (some z) at hzout
      cases hb : tgt with
      | error e=>simp [hb,bind,Except.bind] at hzout
      | ok b=>
        have hconfinement := carryLoopOutside_checkedOff hf hstep hsz hcar hk hstack htargets
          (fun k _ hq=>hSweep k hq) hax' hc.1.2 b hb
        have hready : FinishReady g' b.snd := ht b hb
        have hplayer : imageRegion R f b.snd.player := by
          rw [hconfinement.2]
          exact image_mem hq
        simp [hb,bind,Except.bind,Pure.pure,Except.pure] at hzout
        subst z
        exact OutsideBasic.trans hout (OutsideBasic.trans hconfinement.1 (finish_preserves hready.1 hplayer))
  · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
    simp [hz',Pure.pure,Except.pure] at hzout
end HyperbolicBugma.ReadAudit
