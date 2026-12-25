import GameRules

namespace HyperbolicBugma.PushFrame
open HyperbolicBugma.Game

def heading (off : Nat → Nat) (q h : Nat) : Nat := (h+off q)%4

theorem heading_transport (off : Nat → Nat) (q r h hd d : Nat)
    (hh : h<4) (hhd : hd<4) (hd' : d<4) :
    (heading off q h + heading off r hd + 4-heading off q d)%4 =
      heading off r ((h+hd+4-d)%4) := by
  unfold heading
  omega

def relabel (f off : Nat → Nat) (mvs : List (Nat×Nat×Nat)) : List (Nat×Nat×Nat) :=
  mvs.map (fun (a,b,h) => (f a,f b,heading off b h))

/-- Exactly the chain of reads/edges used by a push planner. A difference
    in unrelated map cells is harmless; a consumed wall or occupied cell is
    preserved. The protected cell is matched only when tested. -/
def agree (g g' : Geometry) (s t : State) (f off : Nat → Nat) (p : Option Nat) :
    Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | fuel+1,q,d =>
    t.cells[f q]!.id=s.cells[q]!.id ∧
    t.cells[f q]!.h=heading off q s.cells[q]!.h ∧
    s.cells[q]!.h<4 ∧ d<4 ∧
    ((p.map f) != some (f q)) = (p != some q) ∧
    (if s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q then True else
      match step g q d with
      | none => step g' (f q) (heading off q d)=none
      | some (r,hd) =>
        hd<4 ∧ step g' (f q) (heading off q d)=some (f r,heading off r hd) ∧
        agree g g' s t f off p fuel r hd)

theorem push_relabel {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agree g g' s t f off p fuel q d) :
    pushPlanAux g' t (p.map f) fuel (f q) (heading off q d) =
      (pushPlanAux g s p fuel q d).map (relabel f off) := by
  induction fuel generalizing q d with
  | zero => rfl
  | succ fuel ih =>
    simp only [agree] at h
    obtain ⟨hid,hh,hhd,hdp,hp,hstep⟩ := h
    by_cases he : s.cells[q]!.id=0
    · simp [pushPlanAux,hid,he,relabel]
    · by_cases hh' : (heart s.cells[q]!.id && p != some q)=true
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



/-- True when the finite consumed chain has a genuine terminal read, not a
    fuel exhaustion. A rejected push can be grounded, just like a successful
    one (e.g. its next cell is a wall or a protected object). -/
def grounded (g : Geometry) (s : State) (p : Option Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,q,d =>
    if s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q then true
    else match step g q d with
      | none => true
      | some (r,hd) => grounded g s p fuel r hd

theorem greater_fuel {g : Geometry} {s : State} {p : Option Nat} {fuel q d : Nat}
    (h : grounded g s p fuel q d = true) (extra : Nat) :
    pushPlanAux g s p (fuel+extra) q d = pushPlanAux g s p fuel q d := by
  induction fuel generalizing q d with
  | zero => simp [grounded] at h
  | succ fuel ih =>
    rw [show fuel+1+extra=fuel+extra+1 by omega]
    by_cases he : s.cells[q]!.id=0
    · simp [pushPlanAux,he]
    · by_cases hh : (heart s.cells[q]!.id && p != some q)=true
      · have hh' : heart s.cells[q]!.id=true ∧ (p != some q)=true := by simpa only [Bool.and_eq_true] using hh
        have hz : (s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q)=false := by
          simp [he,hh'.1,show p≠some q from bne_iff_ne.mp hh'.2]
        simp only [grounded,hz,Bool.false_eq_true,if_false] at h
        simp only [pushPlanAux,beq_iff_eq,he,if_false,hh,if_true]
        cases hs : step g q d with
        | none => rfl
        | some z =>
          rcases z with ⟨r,hd⟩
          rw [hs] at h
          simp only [hs,bind,Option.bind]
          rw [ih h]
      · simp [pushPlanAux,he,hh]

theorem grounded_relabel {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agree g g' s t f off p fuel q d) :
    grounded g' t (p.map f) fuel (f q) (heading off q d) = grounded g s p fuel q d := by
  induction fuel generalizing q d with
  | zero => rfl
  | succ fuel ih =>
    simp only [agree] at h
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
theorem push_frame {g g' : Geometry} {s t : State} {f off : Nat → Nat} {p : Option Nat}
    {fuel q d : Nat} (h : agree g g' s t f off p fuel q d)
    (hs : grounded g s p fuel q d=true)
    (hm : fuel≤g.rows.size+1) (hm' : fuel≤g'.rows.size+1) :
    pushPlan g' t (f q) (heading off q d) (p.map f) =
      (pushPlan g s q d p).map (relabel f off) := by
  have ht : grounded g' t (p.map f) fuel (f q) (heading off q d)=true := by
    rw [grounded_relabel h,hs]
  unfold pushPlan
  rw [show g.rows.size+1=fuel+(g.rows.size+1-fuel) by omega,
      show g'.rows.size+1=fuel+(g'.rows.size+1-fuel) by omega,
      greater_fuel hs,greater_fuel ht,push_relabel h]

end HyperbolicBugma.PushFrame
