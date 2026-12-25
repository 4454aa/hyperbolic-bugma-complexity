import GuardedScan
import PushFrame
namespace HyperbolicBugma.GuardedPush
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame

def pushReadCheck (R : Nat→Bool) (g : Geometry) (s : State) (p : Option Nat) :
    Nat→Nat→Nat→Bool
  | 0,_,_=>false
  | fuel+1,q,d=>
    R q && canonical s.cells[q]! && decide (d<4) &&
    if s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q then true
    else match step g q d with
      | none=>true
      | some (r,hd)=>decide (hd<4) && pushReadCheck R g s p fuel r hd

theorem grounded_checked {R : Nat→Bool} {g : Geometry} {s : State} {p : Option Nat}
    {fuel q d : Nat} (h : pushReadCheck R g s p fuel q d=true) :
    grounded g s p fuel q d=true := by
  induction fuel generalizing q d with
  | zero=>simp [pushReadCheck] at h
  | succ fuel ih=>
    simp only [pushReadCheck,Bool.and_eq_true] at h
    unfold grounded
    split
    · rfl
    · rename_i hstop
      simp only [hstop,Bool.false_eq_true,if_false] at h
      cases he : step g q d with
      | none=>rfl
      | some z=>
        rcases z with ⟨r,hd⟩
        simp only [he,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
        exact ih h.2.2

theorem protect_eq {f : Nat→Nat} (hf : ∀ x y,f x=f y→x=y)
    (p : Option Nat) (q : Nat) : ((p.map f) != some (f q)) = (p != some q) := by
  cases p with
  | none=>rfl
  | some r=>
    by_cases he : r=q
    · simp [he]
    · have hn : f r≠f q := fun h=>he (hf _ _ h)
      have h1 : ((some (f r) : Option Nat) != some (f q))=true := bne_iff_ne.mpr (fun h=>hn (Option.some.inj h))
      have h2 : ((some r : Option Nat) != some q)=true := bne_iff_ne.mpr (fun h=>he (Option.some.inj h))
      exact h1.trans h2.symm

theorem agreement_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    {p : Option Nat} {fuel q d : Nat} (h : pushReadCheck R g s p fuel q d=true) :
    agree g g' s t f (fun _=>0) p fuel q d := by
  induction fuel generalizing q d with
  | zero=>trivial
  | succ fuel ih =>
    simp only [pushReadCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hc := h.1.1.2
    have he := same_entity hm h.1.1.1 hc
    have Hc : s.cells[q]!.h<4 := by simpa only [canonical,decide_eq_true_eq] using (of_decide_eq_true hc).1
    have hd := h.1.2
    simp only [agree]
    refine ⟨by rw [he],by rw [he]; simp [heading,Nat.mod_eq_of_lt Hc],Hc,hd,protect_eq hf p q,?_⟩
    split
    · trivial
    · rename_i hstop
      simp only [hstop,Bool.false_eq_true,if_false] at h
      have hg:=hstep q d h.1.1.1 hd
      have hd0 : heading (fun _=>0) q d=d := by simp [heading,Nat.mod_eq_of_lt hd]
      rw [hd0]
      cases hh : step g q d with
      | none=>simpa [hh] using hg
      | some z=>
        rcases z with ⟨r,th⟩
        simp only [hh,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at h
        refine ⟨h.2.1,?_,ih h.2.2⟩
        have ht : heading (fun _=>0) r th=th := by simp [heading,Nat.mod_eq_of_lt h.2.1]
        simpa [hh,ht] using hg

theorem push_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    {p : Option Nat} {q d : Nat}
    (h : pushReadCheck R g s p (g.rows.size+1) q d=true)
    (hs : g.rows.size≤g'.rows.size) :
    pushPlan g' t (f q) (heading (fun _=>0) q d) (p.map f)=
      (pushPlan g s q d p).map (relabel f (fun _=>0)) :=
  push_frame (agreement_checked hf hm hstep h) (grounded_checked h) (by omega) (by omega)

end HyperbolicBugma.GuardedPush
