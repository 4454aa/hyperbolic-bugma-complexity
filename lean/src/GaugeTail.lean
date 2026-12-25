import GuardedTail
import GaugeCarryLoop
import GaugeRay
import GaugeFinish
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.FinishFrame HyperbolicBugma.OutsideTransition

def tailFinishTargetOff (f off : Nat→Nat) (g' : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s t : State) : Prop :=
  if enemy s.cells[q]!.id then
    let b:=damage g' t (f q)
    if s.cells[q]!.id==11 then FinishReady g' (damage g' b (f p))
    else FinishReady g' b
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t':=afterMove (f p) (f q) (heading off q nh) t
    if d==0 then FinishReady g' t'
    else
      let stack':=relabelHearts f (heading off) stack
      let targets':=ray g' (f q) (heading off q nh)
      let ks:=List.range' 0 stack.length
      let r : CarryAcc:=⟨[],t'⟩
      ∀ u,carryLoop g' (f p) ((heading off p h+d)%4) (heading off p h) d stack' targets' ks r=.ok u→
        FinishReady g' u.snd
  else True


theorem tail_checkedOff {D : Nat→Nat→Bool} {SweepQ : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hsz : g.rows.size≤g'.rows.size)
    (hm : related (fun q=>R q=true) f off s t)
    (hp : R p=true) (hq : R q=true) (hplayer : s.player=p)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (hax : axialTailCheck g p h q td d stack s=true)
    (hc : tailReadD D SweepQ R g p h q td d stack s=true)
    (ht : tailFinishTargetOff f off g' p h q td d stack s t)
    (hSweep : ∀ k,SweepQ p ((h+d)%4) h (k+1)=true →
      g'.sweep (f p) ((heading off p h+d)%4) (heading off p h) (k+1)=
        (g.sweep p ((h+d)%4) h (k+1)).map (List.map (mapEvent f off))) :
    TailLocal (fun q=>R q=true) f off g g' p h q td d stack s t := by
  unfold tailReadD at hc
  unfold tailFinishTargetOff at ht
  unfold TailLocal
  by_cases hen : enemy s.cells[q]!.id=true
  · simp only [hen,if_true,Bool.and_eq_true] at hc ht ⊢
    have hsr : R s.player=true := by rw [hplayer]; exact hp
    have hda:=damage_checkedOff hm hstep hf hc.1 hsz hsr
    refine ⟨hda,?_⟩
    by_cases hid : s.cells[q]!.id==11
    · simp only [hid,if_true,Bool.and_eq_true] at hc ht ⊢
      have hpr : R (damage g s q).player=true := by rw [damage_keeps_player]; exact hsr
      have hdb:=damage_checkedOff hda hstep hf hc.2.1 hsz hpr
      exact ⟨hdb,finishReadD_checkedOff hdb hstep hf hsz hc.2.2 ht⟩
    · have hid' : (s.cells[q]!.id==11)=false := by simpa using hid
      simp only [hid',Bool.false_eq_true,if_false] at hc ht ⊢
      exact finishReadD_checkedOff hda hstep hf hsz hc.2 ht
  · have heF : enemy s.cells[q]!.id=false := by cases h : enemy s.cells[q]!.id <;> simp_all
    simp only [heF,Bool.false_eq_true,if_false] at hc ht ⊢
    by_cases hz : s.cells[q]!.id==0
    · simp only [hz,if_true] at hc ht ⊢
      let nh:=(td+4-d)%4
      let s':=afterMove p q nh s
      let t':=afterMove (f p) (f q) (heading off q nh) t
      have hinj : injectOn (fun q=>R q=true) f := fun _ _ he=>hf _ _ he
      have hnew := related_write (related_clear hm hinj hp) hinj (id:=1) (h:=nh) hq
      have hrel : related (fun q=>R q=true) f off s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
      by_cases hd : d==0
      · simp only [hd,if_true] at hc ht ⊢
        exact finishReadD_checkedOff hrel hstep hf hsz hc ht
      · have hd' : (d==0)=false := by simpa using hd
        simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc ht ⊢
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
        have hcarry := carryLocal_checkedOff hf hstep hsz hcar hk hstack htargets (fun k _ hq=>hSweep k hq) hax' hc.1.2
        refine ⟨hcarry,?_⟩
        intro a b ha hb
        have hloop := carryLoop_local hcar hcarry
        rw [ha,hb] at hloop
        have hfinish : finishReadD D R g a.snd=true := by simpa [ha] using hc.2
        exact finishReadD_checkedOff hloop.1 hstep hf hsz hfinish (ht b hb)
    · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
      simp [hz']


end HyperbolicBugma.ReadAudit
