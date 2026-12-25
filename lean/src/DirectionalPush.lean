import DirectionalReadPrimitives
import DirectionalScan
import GuardedPushSound
namespace HyperbolicBugma.GuardedPush
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame

theorem pushReadD_old {D : Nat→Nat→Bool} {R : Nat→Bool} {g : Geometry} {s : State}
    {p : Option Nat} {fuel q d : Nat}
    (h : pushReadD D R g s p fuel q d=true) :
    pushReadCheck R g s p fuel q d=true := by
  induction fuel generalizing q d with
  | zero=>simp [pushReadD] at h
  | succ fuel ih=>
    simp only [pushReadD,Bool.and_eq_true] at h
    simp only [pushReadCheck,Bool.and_eq_true]
    refine ⟨h.1,?_⟩
    split
    · rfl
    · rename_i hh
      simp only [hh,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      cases he : step g q d with
      | none=>rfl
      | some z=>
        rcases z with ⟨r,hd⟩
        simp only [he,Bool.and_eq_true] at h
        simp only [Bool.and_eq_true]
        exact ⟨h.2.2.1,ih h.2.2.2⟩

theorem agreement_checkedD {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {p : Option Nat} {fuel q d : Nat} (h : pushReadD D R g s p fuel q d=true) :
    agree g g' s t f (fun _=>0) p fuel q d := by
  induction fuel generalizing q d with
  | zero=>trivial
  | succ fuel ih =>
    simp only [pushReadD,Bool.and_eq_true,decide_eq_true_eq] at h
    have hc := h.1.1.2
    have he := same_entity hm h.1.1.1 hc
    have Hc : s.cells[q]!.h<4 := (of_decide_eq_true hc).1
    have hd := h.1.2
    simp only [agree]
    refine ⟨by rw [he],by rw [he]; simp [heading,Nat.mod_eq_of_lt Hc],Hc,hd,protect_eq hf p q,?_⟩
    split
    · trivial
    · rename_i hstop
      simp only [hstop,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      have hg:=hstep q d h.1.1.1 h.2.1 hd
      have hd0 : heading (fun _=>0) q d=d := by simp [heading,Nat.mod_eq_of_lt hd]
      rw [hd0]
      cases hh : step g q d with
      | none=>simpa [hh] using hg
      | some z=>
        rcases z with ⟨r,th⟩
        simp only [hh,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at h
        refine ⟨h.2.2.1,?_,ih h.2.2.2⟩
        have ht : heading (fun _=>0) r th=th := by simp [heading,Nat.mod_eq_of_lt h.2.2.1]
        simpa [hh,ht] using hg

theorem push_checkedD {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {p : Option Nat} {q d : Nat}
    (h : pushReadD D R g s p (g.rows.size+1) q d=true)
    (hs : g.rows.size≤g'.rows.size) :
    pushPlan g' t (f q) (heading (fun _=>0) q d) (p.map f)=
      (pushPlan g s q d p).map (relabel f (fun _=>0)) :=
  push_frame (agreement_checkedD hf hm hstep h) (grounded_checked (pushReadD_old h)) (by omega) (by omega)

end HyperbolicBugma.GuardedPush
