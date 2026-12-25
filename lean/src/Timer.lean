import Std

/-! Abstract double-lock timer of the Hyperbolic Bugma certificate.
    No external facts, axioms or sorry are used in this file. -/
namespace HyperbolicBugma

inductive Port where
  | c0 | c1 | t0 | t1
  deriving DecidableEq, Repr

structure Lock where
  b : Bool
  t : Bool
  deriving DecidableEq, Repr

/-- The six legal directed traversals of an interaction lock. -/
def Lock.cross (q : Lock) (p : Port) : Option (Port × Lock) :=
  match p with
  | .c0 => if q.b then none else some (.c1, {q with b := true})
  | .c1 => if q.b then some (.c0, {q with b := false}) else none
  | .t0 => if q.b && !q.t then some (.t1, {q with t := true}) else none
  | .t1 => if q.b && q.t then some (.t0, {q with t := false}) else none

inductive Place where
  | A | B | C | D | X
  deriving DecidableEq, Repr

inductive Action where
  | lockU | lockV | child
  deriving DecidableEq, Repr

/-- `right` records which endpoint configuration of the child is available.
    The child traversal is a macro edge, expanded recursively below. -/
structure State where
  p : Place
  u : Lock
  v : Lock
  right : Bool
  deriving DecidableEq, Repr

/-- Wiring table: both control channels are D--X; target channels are A--C and B--C. -/
def portAt (isU : Bool) : Place → Option Port
  | .A => if isU then some .t0 else none
  | .B => if isU then none else some .t0
  | .C => some .t1
  | .D => some .c0
  | .X => some .c1

def placeAt (isU : Bool) : Port → Place
  | .c0 => .D
  | .c1 => .X
  | .t0 => if isU then .A else .B
  | .t1 => .C

def lockStep (isU : Bool) (s : State) : Option (Action × State) := do
  let p ← portAt isU s.p
  let (p', q') ← (if isU then s.u else s.v).cross p
  if isU then pure (.lockU, {s with p := placeAt isU p', u := q'})
  else pure (.lockV, {s with p := placeAt isU p', v := q'})

def childStep (s : State) : Option (Action × State) :=
  if s.p == .C && !s.right then some (.child, {s with p := .D, right := true})
  else if s.p == .D && s.right then some (.child, {s with p := .C, right := false})
  else none

def next (s : State) : List (Action × State) :=
  [lockStep true s, lockStep false s, childStep s].filterMap id

private def q10 : Lock := ⟨true, false⟩
private def q01 : Lock := ⟨false, true⟩
private def q11 : Lock := ⟨true, true⟩

def s0 : State := ⟨.A, q10, q01, false⟩
def s1 : State := ⟨.C, q11, q01, false⟩
def s2 : State := ⟨.D, q11, q01, true⟩
def s3 : State := ⟨.X, q11, q11, true⟩
def s4 : State := ⟨.D, q01, q11, true⟩
def s5 : State := ⟨.C, q01, q11, false⟩
def s6 : State := ⟨.B, q01, q10, false⟩

def trace : List State := [s0,s1,s2,s3,s4,s5,s6]

/-- Exhaustive computation from the lock rules, not assumptions on the graph. -/
theorem next0 : next s0 = [(.lockU,s1)] := by decide
theorem next1 : next s1 = [(.lockU,s0),(.child,s2)] := by decide
theorem next2 : next s2 = [(.lockV,s3),(.child,s1)] := by decide
theorem next3 : next s3 = [(.lockU,s4),(.lockV,s2)] := by decide
theorem next4 : next s4 = [(.lockU,s3),(.child,s5)] := by decide
theorem next5 : next s5 = [(.lockV,s6),(.child,s4)] := by decide
theorem next6 : next s6 = [(.lockV,s5)] := by decide

theorem trace_distinct : trace.Nodup := by decide

/-- The two counters separately record lock traversals and child calls. -/
def lockRank (s : State) : Nat :=
  if s = s0 then 0 else if s = s1 then 1 else if s = s2 then 1
  else if s = s3 then 2 else if s = s4 then 3 else if s = s5 then 3 else 4

def childRank (s : State) : Nat :=
  if s = s0 then 0 else if s = s1 then 0 else if s = s2 then 1
  else if s = s3 then 1 else if s = s4 then 1 else 2

def lockCost (a : Action) : Nat := if a = .child then 0 else 1
def childCost (a : Action) : Nat := if a = .child then 1 else 0

def verifiedStep (s : State) (move : Action × State) : Bool :=
  decide (move.2 ∈ trace ∧ lockRank move.2 ≤ lockRank s + lockCost move.1 ∧
    childRank move.2 ≤ childRank s + childCost move.1)

theorem verifiedTable : trace.all (fun s => (next s).all (verifiedStep s)) = true := by decide

theorem step_bound {s t : State} {a : Action} (hs : s ∈ trace) (ht : (a,t) ∈ next s) :
    t ∈ trace ∧ lockRank t ≤ lockRank s + lockCost a ∧
    childRank t ≤ childRank s + childCost a := by
  have h := List.all_eq_true.mp verifiedTable s hs
  have h' := List.all_eq_true.mp h (a,t) ht
  exact of_decide_eq_true h'

inductive Walk : State → State → Nat → Nat → Prop where
  | nil (s) : Walk s s 0 0
  | cons {s t u a l c} : (a,t) ∈ next s → Walk t u l c →
      Walk s u (lockCost a + l) (childCost a + c)

theorem walk_bound {s t : State} {l c : Nat} (w : Walk s t l c) (hs : s ∈ trace) :
    t ∈ trace ∧ lockRank t ≤ lockRank s + l ∧ childRank t ≤ childRank s + c := by
  induction w with
  | nil => exact ⟨hs, by omega, by omega⟩
  | cons h _ ih =>
    obtain ⟨ht,hl,hc⟩ := step_bound hs h
    obtain ⟨hu,hl',hc'⟩ := ih ht
    exact ⟨hu, by omega, by omega⟩

theorem forward_walk : Walk s0 s6 4 2 := by
  exact Walk.cons (a := .lockU) (t := s1) (by simp [next0])
    (Walk.cons (a := .child) (t := s2) (by simp [next1])
    (Walk.cons (a := .lockV) (t := s3) (by simp [next2])
    (Walk.cons (a := .lockU) (t := s4) (by simp [next3])
    (Walk.cons (a := .child) (t := s5) (by simp [next4])
    (Walk.cons (a := .lockV) (t := s6) (by simp [next5]) (Walk.nil s6))))))

theorem macro_lower {l c : Nat} (w : Walk s0 s6 l c) : 4 ≤ l ∧ 2 ≤ c := by
  obtain ⟨_,hl,hc⟩ := walk_bound w (by simp [trace])
  have h0 : lockRank s0 = 0 := by decide
  have h1 : lockRank s6 = 4 := by decide
  have h2 : childRank s0 = 0 := by decide
  have h3 : childRank s6 = 2 := by decide
  omega

/-- Abstract recursive macro expansion: each lock traversal costs one, each child call costs its optimum. -/
def idealDistance : Nat → Nat
  | 0 => 1
  | n+1 => 2 * idealDistance n + 4

def lockTraversals : Nat → Nat
  | 0 => 0
  | n+1 => 2 * lockTraversals n + 4

theorem ideal_closed_add (n : Nat) : idealDistance n + 4 = 5 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [idealDistance, Nat.pow_succ]; omega

theorem ideal_closed (n : Nat) : idealDistance n = 5 * 2^n - 4 := by
  have h := ideal_closed_add n
  omega

theorem locks_closed_add (n : Nat) : lockTraversals n + 4 = 4 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [lockTraversals, Nat.pow_succ]; omega

theorem locks_closed (n : Nat) : lockTraversals n = 4 * (2^n - 1) := by
  have h := locks_closed_add n
  omega

/-- A recursive run records all child traversals, including backtracking.
    The bottom edge is reversible: a traversal has odd positive length. -/
def Run : Nat → Nat → Nat → Prop
  | 0, steps, locks => ∃ k : Nat, steps = 2*k + 1 ∧ locks = 0
  | n+1, steps, locks => ∃ l c : Nat, ∃ children : List (Nat × Nat),
      Walk s0 s6 l c ∧ children.length = c ∧
      (∀ a ∈ children, Run n a.1 a.2) ∧
      steps = l + (children.map Prod.fst).sum ∧
      locks = l + (children.map Prod.snd).sum

private theorem sum_bound {α : Type} (f : α → Nat) (k : Nat) (xs : List α)
    (h : ∀ x ∈ xs, k ≤ f x) : xs.length * k ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [Nat.succ_mul]
    omega

/-- The abstract recursive model has simultaneous sharp lower bounds on
    direction inputs and active lock traversals. -/
theorem run_lower (n : Nat) {steps locks : Nat} (h : Run n steps locks) :
    idealDistance n ≤ steps ∧ lockTraversals n ≤ locks := by
  induction n generalizing steps locks with
  | zero =>
    obtain ⟨k,hk,hl⟩ := h
    simp [idealDistance, lockTraversals, hk, hl]
  | succ n ih =>
    obtain ⟨l,c,xs,hw,hc,hxs,hs,hl⟩ := h
    obtain ⟨hlmin,hcmin⟩ := macro_lower hw
    have hb := sum_bound Prod.fst (idealDistance n) xs (fun x hx => (ih (hxs x hx)).1)
    have hb' := sum_bound Prod.snd (lockTraversals n) xs (fun x hx => (ih (hxs x hx)).2)
    rw [hc] at hb hb'
    have hm := Nat.mul_le_mul_right (idealDistance n) hcmin
    have hm' := Nat.mul_le_mul_right (lockTraversals n) hcmin
    simp [idealDistance, lockTraversals, hs, hl]
    exact ⟨by omega, by omega⟩

/-- The sharp pair is attained at every depth by the six-edge macro path. -/
theorem run_witness (n : Nat) : Run n (idealDistance n) (lockTraversals n) := by
  induction n with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ n ih =>
    refine ⟨4,2,[(idealDistance n, lockTraversals n), (idealDistance n, lockTraversals n)],
      forward_walk, rfl, ?_, ?_, ?_⟩
    · intro a ha
      simp at ha
      subst a
      exact ih
    · simp [idealDistance]
      omega
    · simp [lockTraversals]
      omega

theorem exact_abstract_optimum (n : Nat) :
    Run n (5*2^n-4) (4*(2^n-1)) ∧
    ∀ steps locks, Run n steps locks → 5*2^n-4 ≤ steps ∧ 4*(2^n-1) ≤ locks := by
  rw [← ideal_closed, ← locks_closed]
  exact ⟨run_witness n, fun _ _ h => run_lower n h⟩

/-- Costs quoted in the physical port-distance table. The correspondence to actual
    game steps and optimality of the table are separate proof obligations. -/
def portCost : Nat → Nat
  | 0 => 3422
  | n+1 => 2 * portCost n + 20366

theorem portCost_closed_add (n : Nat) : portCost n + 20366 = 11894 * 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih => simp [portCost, Nat.pow_succ] at *; omega

theorem portCost_closed (n : Nat) : portCost n + 10 = 11894 * 2^(n+1) - 20356 := by
  have h := portCost_closed_add n
  omega

end HyperbolicBugma
