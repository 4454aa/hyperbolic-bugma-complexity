import GuardedTail
import DirectionalCarryLoop
import DirectionalRay
import DirectionalFinish
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.FinishFrame HyperbolicBugma.OutsideTransition

theorem finishReadD_checked {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    (hf : ∀ x y,f x=f y→x=y)
    (hsz : g.rows.size≤g'.rows.size)
    (hc : finishReadD D R g s=true) (ht : FinishReady g' t) :
    related (fun q=>R q=true) f (fun _=>0) (finish g s) (finish g' t) := by
  simp only [finishReadD,Bool.and_eq_true] at hc
  have hOld : finishReadStrong R g s=true := by
    simp [finishReadStrong,directionTopScan_old hc.1.1,hc.1.2,hc.2]
  have hr:=ready_checked hOld
  exact finish_checkedD hm hstep hf hsz hc.1.1 hr.1 ht.1 hr.2 ht.2

theorem tail_checkedD {D : Nat→Nat→Bool} {SweepQ : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    {p h q td d : Nat} {stack : List (Nat×Nat×Nat)} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    (hsz : g.rows.size≤g'.rows.size)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hp : R p=true) (hq : R q=true) (hplayer : s.player=p)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (hc : tailReadD D SweepQ R g p h q td d stack s=true)
    (ht : tailFinishTarget f g' p h q td d stack s t)
    (hSweep : ∀ k,SweepQ p ((h+d)%4) h (k+1)=true →
      g'.sweep (f p) ((heading (fun _=>0) p h+d)%4) (heading (fun _=>0) p h) (k+1)=
        (g.sweep p ((h+d)%4) h (k+1)).map (List.map (mapEvent f (fun _=>0)))) :
    TailLocal (fun q=>R q=true) f (fun _=>0) g g' p h q td d stack s t := by
  unfold tailReadD at hc
  unfold tailFinishTarget at ht
  unfold TailLocal
  by_cases hen : enemy s.cells[q]!.id=true
  · simp only [hen,if_true,Bool.and_eq_true] at hc ht ⊢
    have hsr : R s.player=true := by rw [hplayer]; exact hp
    have hda:=damage_checkedD hm hstep hf hc.1 hsz hsr
    refine ⟨hda,?_⟩
    by_cases hid : s.cells[q]!.id==11
    · simp only [hid,if_true,Bool.and_eq_true] at hc ht ⊢
      have hpr : R (damage g s q).player=true := by rw [damage_keeps_player]; exact hsr
      have hdb:=damage_checkedD hda hstep hf hc.2.1 hsz hpr
      exact ⟨hdb,finishReadD_checked hdb hstep hf hsz hc.2.2 ht⟩
    · have hid' : (s.cells[q]!.id==11)=false := by simpa using hid
      simp only [hid',Bool.false_eq_true,if_false] at hc ht ⊢
      exact finishReadD_checked hda hstep hf hsz hc.2 ht
  · have heF : enemy s.cells[q]!.id=false := by cases h : enemy s.cells[q]!.id <;> simp_all
    simp only [heF,Bool.false_eq_true,if_false] at hc ht ⊢
    by_cases hz : s.cells[q]!.id==0
    · simp only [hz,if_true] at hc ht ⊢
      let nh:=(td+4-d)%4
      let s':=afterMove p q nh s
      let t':=afterMove (f p) (f q) (heading (fun _=>0) q nh) t
      have hinj : injectOn (fun q=>R q=true) f := fun _ _ he=>hf _ _ he
      have hnew := related_write (related_clear hm hinj hp) hinj (id:=1) (h:=nh) hq
      have hrel : related (fun q=>R q=true) f (fun _=>0) s' t' := ⟨hnew.1,rfl,hnew.2.2⟩
      by_cases hd : d==0
      · simp only [hd,if_true] at hc ht ⊢
        exact finishReadD_checked hrel hstep hf hsz hc ht
      · have hd' : (d==0)=false := by simpa using hd
        simp only [hd',Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc ht ⊢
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
          exact rayPrefix_get_headingD hstep hc.1.1.1 (Nat.le_trans hc.1.1.1 hsz) (hk k hki) hc.1.1.2
        have hcarry := carryLocal_checkedD hf hstep hsz hcar hk hstack htargets (fun k _ hq=>hSweep k hq) hc.1.2
        refine ⟨hcarry,?_⟩
        intro a b ha hb
        have hloop := carryLoop_local hcar hcarry
        rw [ha,hb] at hloop
        have hfinish : finishReadD D R g a.snd=true := by simpa [ha] using hc.2
        exact finishReadD_checked hloop.1 hstep hf hsz hfinish (ht b hb)
    · have hz' : (s.cells[q]!.id==0)=false := by simpa using hz
      simp [hz']


end HyperbolicBugma.ReadAudit
