import StripLayout
import RouteContraction

namespace HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripLayout
open HyperbolicBugma.RouteContraction

/-- At a crossing the two channels are different vertices. The ordinary
    corner is represented by a zero-distance turn between them. The
    positive lower-stem indices exclude the device center (its terminal). -/
inductive Node where
  | terminal (p : Port)
  | stub (p : Port) (k : Nat)
  | hor (p : Nat×Nat)
  | ver (p : Nat×Nat)
  deriving DecidableEq, Repr

def End {b : Nat} (w : Wire b) (p : Port) : Prop :=
  p=w.lo ∨ p=w.hi

def Own {b : Nat} (w : Wire b) : Node→Prop
  | .terminal p => End w p
  | .stub p k => End w p ∧ 1≤k ∧ k≤stemLength p.side
  | .hor p => H w p
  | .ver p => V w p

/-- All elementary movement relations of the drawn wire, before adding
    the separately defined device transitions. -/
inductive Forward {b : Nat} (w : Wire b) : Node→Node→Prop where
  | enter {p} : End w p → Forward w (.terminal p) (.stub p 1)
  | stem {p k} : End w p → 1≤k → k+1≤stemLength p.side →
      Forward w (.stub p k) (.stub p (k+1))
  | top {p} : End w p → Forward w (.stub p (stemLength p.side)) (.ver (x p,3))
  | vert {p k} : End w p → 3≤k → k+1≤row w →
      Forward w (.ver (x p,k)) (.ver (x p,k+1))
  | turn {p} : End w p → Forward w (.ver (x p,row w)) (.hor (x p,row w))
  | horiz {k} : x w.lo≤k → k+1≤x w.hi →
      Forward w (.hor (k,row w)) (.hor (k+1,row w))

def Move {b : Nat} (w : Wire b) (p q : Node) : Prop :=
  Forward w p q ∨ Forward w q p

theorem move_sym {b : Nat} {w : Wire b} {p q : Node} :
    Move w p q → Move w q p := Or.symm

theorem len_positive (s : Fin 4) : 1≤stemLength s := by
  unfold stemLength
  split <;> (try split) <;> omega

theorem len_bound (s : Fin 4) : stemLength s≤8 := by
  unfold stemLength
  split <;> (try split) <;> omega

theorem end_x {b : Nat} {w : Wire b} {p : Port} (h : End w p) :
    x p=x w.lo ∨ x p=x w.hi := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem end_interval {b : Nat} {w : Wire b} {p : Port} (h : End w p) :
    x w.lo≤x p ∧ x p≤x w.hi := by
  have ho := w.ordered
  rcases end_x h with h|h <;> omega

theorem forward_owned {b : Nat} {w : Wire b} {p q : Node}
    (h : Forward w p q) : Own w p ∧ Own w q := by
  have hr := (row_bounds w).1
  cases h with
  | @enter p he => exact ⟨he,he,by omega,len_positive p.side⟩
  | @stem p k he hk hb => exact ⟨⟨he,hk,by omega⟩,he,by omega,hb⟩
  | @top p he => exact ⟨⟨he,len_positive p.side,by omega⟩,end_x he,by omega,by omega⟩
  | @vert p k he hk hb =>
    exact ⟨⟨end_x he,hk,by omega⟩,end_x he,by omega,hb⟩
  | @turn p he =>
    exact ⟨⟨end_x he,by omega,Nat.le_refl _⟩,rfl,end_interval he⟩
  | @horiz k hl hh =>
    exact ⟨⟨rfl,hl,by omega⟩,rfl,by omega,hh⟩

theorem move_owned {b : Nat} {w : Wire b} {p q : Node}
    (h : Move w p q) : Own w p ∧ Own w q := by
  rcases h with h|h
  · exact forward_owned h
  · exact (forward_owned h).symm

theorem ends_disjoint {b : Nat} {u v : Wire b} {p : Port}
    (hd : socketsDisjoint u v) (hu : End u p) : ¬End v p := by
  intro hv
  rcases hu with h|h <;> rcases hv with k|k <;>
    rw [h] at k
  · exact hd.1 k
  · exact hd.2.1 k
  · exact hd.2.2.1 k
  · exact hd.2.2.2 k

theorem owners_disjoint {b : Nat} {u v : Wire b} {p : Node}
    (hd : socketsDisjoint u v) (hu : Own u p) : ¬Own v p := by
  cases p with
  | terminal p => exact ends_disjoint hd hu
  | stub p k => intro h; exact ends_disjoint hd hu.1 h.1
  | hor p => exact horizontal_disjoint hd hu
  | ver p => exact vertical_disjoint hd hu

theorem stem_path {b : Nat} {w : Wire b} {p : Port} (he : End w p)
    (k : Nat) (hk : 1≤k) (hb : k≤stemLength p.side) :
    Reach (Move w) (.terminal p) (.stub p k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      exact Reach.snoc (Reach.refl _) (Or.inl (Forward.enter he))
    · have hh := ih (by omega) (by omega)
      exact Reach.snoc hh (Or.inl (Forward.stem he (by omega) hb))

theorem vert_path {b : Nat} {w : Wire b} {p : Port} (he : End w p)
    (k : Nat) (hk : 3+k≤row w) :
    Reach (Move w) (.ver (x p,3)) (.ver (x p,3+k)) := by
  induction k with
  | zero => exact Reach.refl _
  | succ k ih =>
    have hh := ih (by omega)
    exact Reach.snoc hh (Or.inl (Forward.vert he (by omega) (by omega)))

theorem horizontal_path {b : Nat} (w : Wire b) (k : Nat) (hk : x w.lo+k≤x w.hi) :
    Reach (Move w) (.hor (x w.lo,row w)) (.hor (x w.lo+k,row w)) := by
  induction k with
  | zero => exact Reach.refl _
  | succ k ih =>
    have hh := ih (by omega)
    exact Reach.snoc hh (Or.inl (Forward.horiz (by omega) (by omega)))

theorem endpoint_to_corner {b : Nat} {w : Wire b} {p : Port} (he : End w p) :
    Reach (Move w) (.terminal p) (.hor (x p,row w)) := by
  have h1 := stem_path he (stemLength p.side) (len_positive p.side) (Nat.le_refl _)
  have h2 : Reach (Move w) (.terminal p) (.ver (x p,3)) :=
    Reach.snoc h1 (Or.inl (Forward.top he))
  have hh := (row_bounds w).1
  have h3 := vert_path he (row w-3) (by omega)
  rw [show 3+(row w-3)=row w from by omega] at h3
  exact Reach.snoc (reach_trans h2 h3) (Or.inl (Forward.turn he))

theorem wire_path {b : Nat} (w : Wire b) :
    Reach (Move w) (.terminal w.lo) (.terminal w.hi) := by
  have h1 := endpoint_to_corner (w:=w) (Or.inl rfl)
  have h2 := endpoint_to_corner (w:=w) (Or.inr rfl)
  have ho := w.ordered
  have h3 := horizontal_path w (x w.hi-x w.lo) (by omega)
  rw [show x w.lo+(x w.hi-x w.lo)=x w.hi from by omega] at h3
  exact reach_trans (reach_trans h1 h3) (reach_reverse move_sym h2)

/-- All corner/line/stem cells and their channels are already determined
    by the coordinates. Distinct edges satisfy socket disjointness. -/
def subdivision {I : Type} {b : Nat} (w : I→Wire b)
    (hd : ∀ {i j : I}, i≠j→socketsDisjoint (w i) (w j)) :
    Subdivision I Node Port where
  terminal := Node.terminal
  left i := (w i).lo
  right i := (w i).hi
  owns i := Own (w i)
  wire i := Move (w i)
  terminal_inj h := by cases h; rfl
  terminal_owns _ _ := Iff.rfl
  owner_unique := by
    intro i j v hi hj
    by_cases he : i=j
    · exact he
    · exact False.elim (owners_disjoint (hd he) hi hj)
  wire_owned := move_owned
  wire_path i := wire_path (w i)
  wire_symmetric := move_sym

/-- The explicit strip is exactly equivalent, for reachability, to the
    stateful network with all of its ideal lock transitions. -/
theorem strip_reach_iff {I S : Type} {b : Nat} (w : I→Wire b)
    (hd : ∀ {i j : I}, i≠j→socketsDisjoint (w i) (w j))
    (device : (Port×S)→(Port×S)→Prop) {a z : Port×S} :
    Reach (ActualStep (subdivision w hd) device)
      (Node.terminal a.1,a.2) (Node.terminal z.1,z.2) ↔
    Reach (IdealStep (subdivision w hd) device) a z :=
  reach_iff (subdivision w hd) device

end HyperbolicBugma.StripRoutes
