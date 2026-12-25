import GaugeScan
import DirectionalPush
namespace HyperbolicBugma.GuardedPush
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame

/- A vacant terminal has canonical heading zero in both boards; only
   a nonempty entity's heading must be rotated. -/
def agreeGauge (g g' : Geometry) (s t : State) (f off : Nat → Nat) (p : Option Nat) :
    Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | fuel+1,q,d =>
    t.cells[f q]!.id=s.cells[q]!.id ∧
    (s.cells[q]!.id≠0→t.cells[f q]!.h=heading off q s.cells[q]!.h) ∧
    s.cells[q]!.h<4 ∧ d<4 ∧
    ((p.map f) != some (f q)) = (p != some q) ∧
    (if s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q then True else
      match step g q d with
      | none => step g' (f q) (heading off q d)=none
      | some (r,hd) =>
        hd<4 ∧ step g' (f q) (heading off q d)=some (f r,heading off r hd) ∧
        agreeGauge g g' s t f off p fuel r hd)

theorem push_relabelGauge {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agreeGauge g g' s t f off p fuel q d) :
    pushPlanAux g' t (p.map f) fuel (f q) (heading off q d) =
      (pushPlanAux g s p fuel q d).map (relabel f off) := by
  induction fuel generalizing q d with
  | zero => rfl
  | succ fuel ih =>
    simp only [agreeGauge] at h
    obtain ⟨hid,hh0,hhd,hdp,hp,hstep⟩ := h
    by_cases he : s.cells[q]!.id=0
    · simp [pushPlanAux,hid,he,relabel]
    · have hh:=hh0 he
      by_cases hh' : (heart s.cells[q]!.id && p != some q)=true
      · have hz : (s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q)=false := by
          have hh'' : heart s.cells[q]!.id=true ∧ (p != some q)=true := by simpa only [Bool.and_eq_true] using hh'
          simp [he,hh''.1,show p≠some q from bne_iff_ne.mp hh''.2]
        simp only [hz,Bool.false_eq_true,if_false] at hstep
        simp only [pushPlanAux,hid,hh,hp,hh',beq_iff_eq,he,if_false,if_true]
        cases he' : step g q d with
        | none =>
          rw [he'] at hstep
          simp [he',hstep,bind,Option.bind]
        | some z =>
          rcases z with ⟨r,hd⟩
          rw [he'] at hstep
          obtain ⟨h4,hs,hrec⟩ := hstep
          simp only [he',hs,bind,Option.bind]
          rw [ih hrec]
          cases hr : pushPlanAux g s p fuel r hd with
          | none => rfl
          | some xs =>
              simp [hr,relabel,heading_transport off q r s.cells[q]!.h hd d hhd h4 hdp]
      · simp [pushPlanAux,hid,hp,he,hh']



theorem grounded_relabelGauge {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agreeGauge g g' s t f off p fuel q d) :
    grounded g' t (p.map f) fuel (f q) (heading off q d) = grounded g s p fuel q d := by
  induction fuel generalizing q d with
  | zero => rfl
  | succ fuel ih =>
    simp only [agreeGauge] at h
    obtain ⟨hid,_,_,_,hp,hstep⟩ := h
    have hbeq : ((p.map f)==some (f q))=(p==some q) := by
      have h' := congrArg Bool.not hp
      simpa [bne] using h'
    simp only [grounded,hid,hbeq]
    split
    · rfl
    · next hbad =>
      simp only [hbad,if_false] at hstep
      cases hs : step g q d with
      | none =>
        rw [hs] at hstep
        rw [hstep]
      | some z =>
        rcases z with ⟨r,hd⟩
        rw [hs] at hstep
        obtain ⟨_,hst,hrec⟩ := hstep
        rw [hst]
        exact ih hrec

/-- The full push planner may use two different map sizes. If the consumed
    chain ends within both fuel limits, embedding does not change the result. -/
theorem push_frameGauge {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agreeGauge g g' s t f off p fuel q d)
    (hs : grounded g s p fuel q d=true)
    (hm : fuel≤g.rows.size+1) (hm' : fuel≤g'.rows.size+1) :
    pushPlan g' t (f q) (heading off q d) (p.map f) =
      (pushPlan g s q d p).map (relabel f off) := by
  have ht : grounded g' t (p.map f) fuel (f q) (heading off q d)=true := by
    rw [grounded_relabelGauge h,hs]
  unfold pushPlan
  rw [show g.rows.size+1=fuel+(g.rows.size+1-fuel) by omega,
      show g'.rows.size+1=fuel+(g'.rows.size+1-fuel) by omega,
      greater_fuel hs,greater_fuel ht,push_relabelGauge h]

theorem agreement_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {p : Option Nat} {fuel q d : Nat} (h : pushReadD D R g s p fuel q d=true) :
    agreeGauge g g' s t f off p fuel q d := by
  induction fuel generalizing q d with
  | zero=>trivial
  | succ fuel ih =>
    simp only [pushReadD,Bool.and_eq_true,decide_eq_true_eq] at h
    have hc := h.1.1.2
    have hi := related_id hm h.1.1.1
    have Hc : s.cells[q]!.h<4 := (of_decide_eq_true hc).1
    have hd := h.1.2
    simp only [agreeGauge]
    refine ⟨hi,fun hq=>related_heading_nonempty hm h.1.1.1 hq,Hc,hd,protect_eq hf p q,?_⟩
    split
    · trivial
    · rename_i hstop
      simp only [hstop,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      have hg:=hstep q d h.1.1.1 h.2.1 hd
      cases hh : step g q d with
      | none=>simpa [hh] using hg
      | some z=>
        rcases z with ⟨r,th⟩
        simp only [hh,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at h
        refine ⟨h.2.2.1,?_,ih h.2.2.2⟩
        simpa [hh] using hg

theorem push_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat} {s t : State}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {p : Option Nat} {q d : Nat}
    (h : pushReadD D R g s p (g.rows.size+1) q d=true)
    (hs : g.rows.size≤g'.rows.size) :
    pushPlan g' t (f q) (heading off q d) (p.map f)=
      (pushPlan g s q d p).map (relabel f off) :=
  push_frameGauge (agreement_checkedOff hf hm hstep h) (grounded_checked (pushReadD_old h)) (by omega) (by omega)


end HyperbolicBugma.GuardedPush
