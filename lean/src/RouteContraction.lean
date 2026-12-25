import Std

namespace HyperbolicBugma.RouteContraction

inductive Reach {A : Type} (step : A→A→Prop) : A→A→Prop where
  | refl (x) : Reach step x x
  | snoc {a b c} : Reach step a b → step b c → Reach step a c

theorem reach_trans {A : Type} {step : A→A→Prop} {a b c}
    (p : Reach step a b) (q : Reach step b c) : Reach step a c := by
  induction q with
  | refl => exact p
  | snoc _ h ih => exact Reach.snoc ih h

theorem reach_map {A B : Type} {step : A→A→Prop} {step' : B→B→Prop}
    (f : A→B) (h : ∀ {a b}, step a b → step' (f a) (f b))
    {a b} (p : Reach step a b) : Reach step' (f a) (f b) := by
  induction p with
  | refl => exact Reach.refl _
  | snoc _ hs ih => exact Reach.snoc ih (h hs)

theorem reach_reverse {A : Type} {step : A→A→Prop}
    (sym : ∀ {a b}, step a b → step b a) {a b}
    (p : Reach step a b) : Reach step b a := by
  induction p with
  | refl => exact Reach.refl _
  | snoc _ hs ih => exact reach_trans (Reach.snoc (Reach.refl _) (sym hs)) ih

/-- A crossing is represented by two different channel vertices at one
   grid point.  Ownership need only be unique for channel vertices, not
   for bare coordinates.  Device terminals are individual sockets. -/
structure Subdivision (I V P : Type) where
  terminal : P→V
  left : I→P
  right : I→P
  owns : I→V→Prop
  wire : I→V→V→Prop
  terminal_inj : ∀ {p q}, terminal p=terminal q → p=q
  terminal_owns : ∀ i p, owns i (terminal p) ↔ p=left i ∨ p=right i
  owner_unique : ∀ {i j v}, owns i v → owns j v → i=j
  wire_owned : ∀ {i v w}, wire i v w → owns i v ∧ owns i w
  wire_path : ∀ i, Reach (wire i) (terminal (left i)) (terminal (right i))
  wire_symmetric : ∀ {i v w}, wire i v w → wire i w v

variable {I V P S : Type}
variable (r : Subdivision I V P)
variable (device : (P×S)→(P×S)→Prop)

/-- A device transition may update an arbitrary collection of lock
    states. Wire travel never changes them. -/
inductive IdealStep : (P×S)→(P×S)→Prop where
  | device {a b} : device a b → IdealStep a b
  | forward (i : I) (s : S) : IdealStep (r.left i,s) (r.right i,s)
  | backward (i : I) (s : S) : IdealStep (r.right i,s) (r.left i,s)

inductive ActualStep : (V×S)→(V×S)→Prop where
  | device {a b : P×S} : device a b →
      ActualStep (r.terminal a.1,a.2) (r.terminal b.1,b.2)
  | wire (i : I) {v w : V} (s : S) : r.wire i v w →
      ActualStep (v,s) (w,s)

def Rep (r : Subdivision I V P) (v : V) (p : P) : Prop :=
  v=r.terminal p ∨
    ((∀ q, v≠r.terminal q) ∧ ∃ i, r.owns i v ∧ p=r.left i)

theorem rep_terminal {p q : P} (h : Rep r (r.terminal p) q) : p=q := by
  rcases h with h|h
  · exact r.terminal_inj h
  · exact False.elim (h.1 p rfl)

theorem wire_rep {i : I} {v : V} {p : P} (ho : r.owns i v)
    (hr : Rep r v p) : p=r.left i ∨ p=r.right i := by
  rcases hr with he|⟨_,j,hj,he⟩
  · subst v
    exact (r.terminal_owns i p).mp ho
  · have h := r.owner_unique hj ho
    subst j
    exact Or.inl he

theorem connect_owned_endpoints {i : I} {p q : P} (s : S)
    (hp : p=r.left i ∨ p=r.right i) (hq : q=r.left i ∨ q=r.right i) :
    Reach (IdealStep r device) (p,s) (q,s) := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact Reach.refl _
  · exact Reach.snoc (Reach.refl _) (IdealStep.forward i s)
  · exact Reach.snoc (Reach.refl _) (IdealStep.backward i s)
  · exact Reach.refl _

theorem one_step_projection {a b : V×S} {p : P}
    (hr : Rep r a.1 p) (h : ActualStep r device a b) :
    ∃ q, Rep r b.1 q ∧ Reach (IdealStep r device) (p,a.2) (q,b.2) := by
  cases h with
  | @device a b hd =>
    have he := rep_terminal r hr
    subst p
    exact ⟨b.1,Or.inl rfl,Reach.snoc (Reach.refl _) (IdealStep.device hd)⟩
  | @wire i v w s hw =>
    obtain ⟨hv,hw'⟩ := r.wire_owned hw
    have hp := wire_rep r hv hr
    by_cases he : ∃ q, w=r.terminal q
    · obtain ⟨q,rfl⟩ := he
      have hq := (r.terminal_owns i q).mp hw'
      exact ⟨q,Or.inl rfl,connect_owned_endpoints r device s hp hq⟩
    · refine ⟨r.left i,Or.inr ⟨?_,i,hw',rfl⟩,connect_owned_endpoints r device s hp (Or.inl rfl)⟩
      intro q hq
      exact he ⟨q,hq⟩

theorem project {a b : V×S} {p : P} (hr : Rep r a.1 p)
    (h : Reach (ActualStep r device) a b) :
    ∃ q, Rep r b.1 q ∧ Reach (IdealStep r device) (p,a.2) (q,b.2) := by
  induction h with
  | refl => exact ⟨p,hr,Reach.refl _⟩
  | snoc _ h ih =>
    obtain ⟨q,hq,hreach⟩ := ih
    obtain ⟨z,hz,hr'⟩ := one_step_projection r device hq h
    exact ⟨z,hz,reach_trans hreach hr'⟩

def embed (a : P×S) : V×S := (r.terminal a.1,a.2)

theorem lift_one {a b : P×S} (h : IdealStep r device a b) :
    Reach (ActualStep r device) (embed r a) (embed r b) := by
  cases h with
  | device h => exact Reach.snoc (Reach.refl _) (ActualStep.device h)
  | forward i s =>
    exact reach_map (fun v=>(v,s)) (fun h=>ActualStep.wire i s h) (r.wire_path i)
  | backward i s =>
    exact reach_map (fun v=>(v,s)) (fun h=>ActualStep.wire i s h)
      (reach_reverse r.wire_symmetric (r.wire_path i))

theorem lift {a b : P×S} (h : Reach (IdealStep r device) a b) :
    Reach (ActualStep r device) (embed r a) (embed r b) := by
  induction h with
  | refl => exact Reach.refl _
  | snoc _ h ih => exact reach_trans ih (lift_one r device h)

/-- Recover the full stateful source network after subdivision of any
    wires by private channel paths, even for arbitrarily long runs. -/
theorem reach_iff {a b : P×S} :
    Reach (ActualStep r device) (embed r a) (embed r b) ↔
    Reach (IdealStep r device) a b := by
  constructor
  · intro h
    obtain ⟨q,hq,hreach⟩ := project r device (p:=a.1) (Or.inl rfl) h
    have he : b.1=q := rep_terminal r hq
    rw [← he] at hreach
    exact hreach
  · exact lift r device

end HyperbolicBugma.RouteContraction
