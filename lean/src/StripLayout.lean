import Std

namespace HyperbolicBugma.StripLayout

/-- The four sockets at a block, numbered N,E,S,W.  The translation by
   two in x eliminates negative coordinates without changing incidence. -/
structure Port where
  block : Nat
  side : Fin 4
  deriving DecidableEq, Repr

def offset (p : Fin 4) : Nat :=
  if p.val=0 then 2 else if p.val=1 then 4 else if p.val=2 then 5 else 0

def x (p : Port) := 6*p.block+offset p.side

theorem offset_bound (s : Fin 4) : offset s < 6 := by
  unfold offset
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem offset_inj {s t : Fin 4} (h : offset s = offset t) : s=t := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 := by omega
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 := by omega
  apply Fin.ext
  rcases hs with hs|hs|hs|hs <;> rcases ht with ht|ht|ht|ht <;>
    simp [offset,hs,ht] at h ⊢

theorem x_inj {p q : Port} (h : x p = x q) : p=q := by
  have hp := offset_bound p.side
  have hq := offset_bound q.side
  have hb : p.block=q.block := by unfold x at h; omega
  have hs : p.side=q.side := by
    apply offset_inj
    unfold x at h
    omega
  cases p; cases q; simp_all

theorem x_lt_of_block_lt {p q : Port} (h : p.block<q.block) :
    x p<x q := by
  have hp := offset_bound p.side
  unfold x; omega

theorem block_le_of_x_lt {p q : Port} (h : x p<x q) :
    p.block≤q.block := by
  have hq := offset_bound q.side
  unfold x at h; omega

/-- A wire in the ordered layout; the distinct left/right sockets in
   the actual strip are determined by the horizontal coordinate. -/
structure Wire (b : Nat) where
  lo : Port
  hi : Port
  ordered : x lo < x hi
  span : hi.block ≤ lo.block+b

/-- Direct, nongreedy coloring: residue class of the left block plus
    its socket.  The bound is independent of the number of blocks. -/
def row {b : Nat} (w : Wire b) :=
  4*(w.lo.block % (b+1)) + w.lo.side.val + 4

theorem row_bounds {b : Nat} (w : Wire b) :
    4 ≤ row w ∧ row w ≤ 4*(b+1)+3 := by
  have hm := Nat.mod_lt w.lo.block (show 0<b+1 by omega)
  unfold row
  omega

theorem equal_row {b : Nat} {u v : Wire b} (h : row u=row v) :
    u.lo.block%(b+1)=v.lo.block%(b+1) ∧ u.lo.side=v.lo.side := by
  unfold row at h
  constructor
  · omega
  · apply Fin.ext
    omega

theorem congruent_gap {b a c : Nat} (h : a%(b+1)=c%(b+1)) (hle : a<c) :
    a+b<c := by
  have ha := Nat.mod_add_div a (b+1)
  have hc := Nat.mod_add_div c (b+1)
  have hq' : a/(b+1)+1 ≤ c/(b+1) := by
    by_cases hh : a/(b+1)+1 ≤ c/(b+1)
    · exact hh
    · have hq : c/(b+1) ≤ a/(b+1) := by omega
      have hmul := Nat.mul_le_mul_left (b+1) hq
      omega
  have hmul := Nat.mul_le_mul_left (b+1) hq'
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem separated_same_row_ordered {b : Nat} {u v : Wire b}
    (hr : row u=row v) (hl : x u.lo < x v.lo) :
    x u.hi < x v.lo := by
  have ⟨hm,hs⟩ := equal_row hr
  have hle := block_le_of_x_lt hl
  have hlt : u.lo.block < v.lo.block := by
    by_cases hh : u.lo.block<v.lo.block
    · exact hh
    · have he : u.lo.block=v.lo.block := by omega
      unfold x at hl
      rw [he,hs] at hl
      omega
  have hg := congruent_gap hm hlt
  exact x_lt_of_block_lt (show u.hi.block<v.lo.block by
    have hb := u.span
    omega)

theorem separated_same_row {b : Nat} {u v : Wire b}
    (hr : row u=row v) (hd : u.lo≠v.lo) :
    x u.hi < x v.lo ∨ x v.hi < x u.lo := by
  have he : x u.lo≠x v.lo := fun h=>hd (x_inj h)
  rcases Nat.lt_or_gt_of_ne he with h|h
  · exact Or.inl (separated_same_row_ordered hr h)
  · exact Or.inr (separated_same_row_ordered hr.symm h)

/-- Horizontal and vertical runs in the upper strip.  A route contains
   both of its vertical legs, from height 3 to its horizontal row. -/
def H {b : Nat} (w : Wire b) (p : Nat×Nat) : Prop :=
  p.2=row w ∧ x w.lo≤p.1 ∧ p.1≤x w.hi

def V {b : Nat} (w : Wire b) (p : Nat×Nat) : Prop :=
  (p.1=x w.lo ∨ p.1=x w.hi) ∧ 3≤p.2 ∧ p.2≤row w

def socketsDisjoint {b : Nat} (u v : Wire b) : Prop :=
  u.lo≠v.lo ∧ u.lo≠v.hi ∧ u.hi≠v.lo ∧ u.hi≠v.hi

theorem horizontal_disjoint {b : Nat} {u v : Wire b} {p : Nat×Nat}
    (hd : socketsDisjoint u v) (hu : H u p) : ¬H v p := by
  intro hv
  have hr : row u=row v := hu.1.symm.trans hv.1
  rcases separated_same_row hr hd.1 with h|h
  · have a:=hu.2.2; have c:=hv.2.1; omega
  · have a:=hu.2.1; have c:=hv.2.2; omega

theorem vertical_disjoint {b : Nat} {u v : Wire b} {p : Nat×Nat}
    (hd : socketsDisjoint u v) (hu : V u p) : ¬V v p := by
  intro hv
  rcases hu.1 with h|h <;> rcases hv.1 with k|k <;>
    rw [h] at k
  · exact hd.1 (x_inj k)
  · exact hd.2.1 (x_inj k)
  · exact hd.2.2.1 (x_inj k)
  · exact hd.2.2.2 (x_inj k)

/-- Any intersection of distinct wires is strictly inside both runs;
   it can be implemented by the certified opposite-channel crossing.
   No shared segment, corner collision or T-junction is possible. -/
theorem crossing_interior {b : Nat} {u v : Wire b} {p : Nat×Nat}
    (hd : socketsDisjoint u v) (hu : H u p) (hv : V v p) :
    x u.lo<p.1 ∧ p.1<x u.hi ∧ 3<p.2 ∧ p.2<row v := by
  have h1 : x u.lo≠p.1 := by
    intro he
    unfold V at hv
    rw [← he] at hv
    rcases hv.1 with h|h
    · exact hd.1 (x_inj h)
    · exact hd.2.1 (x_inj h)
  have h2 : p.1≠x u.hi := by
    intro he
    unfold V at hv
    rw [he] at hv
    rcases hv.1 with h|h
    · exact hd.2.2.1 (x_inj h)
    · exact hd.2.2.2 (x_inj h)
  have h3 : p.2≠row v := by
    intro he
    have hhv : H v p := by
      unfold H
      refine ⟨he,?_⟩
      have ho := v.ordered
      rcases hv.1 with h|h <;> omega
    exact horizontal_disjoint hd hu hhv
  have hr := (row_bounds u).1
  have a := hu.2.1
  have c := hu.2.2
  have d := hv.2.2
  have e := hu.1
  omega

theorem third_wire_absent {b : Nat} {u v w : Wire b} {p : Nat×Nat}
    (huw : socketsDisjoint u w) (hvw : socketsDisjoint v w)
    (hu : H u p) (hv : V v p) : ¬(H w p ∨ V w p) := by
  intro h
  cases h with
  | inl h => exact horizontal_disjoint huw hu h
  | inr h => exact vertical_disjoint hvw hv h

theorem horizontal_length {b : Nat} (w : Wire b) :
    x w.hi-x w.lo ≤ 6*b+5 := by
  have hs := w.span
  have hh := offset_bound w.hi.side
  unfold x
  omega

/-- Number of unit edges in a route, using the explicit four stems.
   The longer S stem has length 8; all others at most 3. -/
def stemLength (s : Fin 4) : Nat :=
  if s.val=0 then 1 else if s.val=2 then 8 else 3

def edgeLength {b : Nat} (w : Wire b) :=
  stemLength w.lo.side + stemLength w.hi.side +
    2*(row w-3) + (x w.hi-x w.lo)

theorem edge_length_bound {b : Nat} (w : Wire b) :
    edgeLength w ≤ 14*b+29 := by
  have hs (s : Fin 4) : stemLength s ≤ 8 := by
    unfold stemLength
    split <;> (try split) <;> omega
  have ha := hs w.lo.side
  have hb := hs w.hi.side
  have hr := (row_bounds w).2
  have hh := horizontal_length w
  unfold edgeLength
  omega

def localStem (s : Fin 4) : List (Nat×Nat) :=
  if s.val=0 then [(2,2),(2,3)] else
  if s.val=1 then [(2,2),(3,2),(4,2),(4,3)] else
  if s.val=2 then [(2,2),(2,1),(2,0),(3,0),(4,0),(5,0),(5,1),(5,2),(5,3)] else
  [(2,2),(1,2),(0,2),(0,3)]

def stem (p : Port) : List (Nat×Nat) :=
  (localStem p.side).map (fun (a,b)=>(6*p.block+a,b))

theorem bounded_stems_finite :
    ∀ (u v : Fin 4) (a : Fin 6) (b : Fin 4), u≠v →
      (a.val,b.val)∈localStem u → (a.val,b.val)∈localStem v →
      (a.val,b.val)=(2,2) := by decide

theorem stem_bounds (u : Fin 4) (p : Nat×Nat) (h : p∈localStem u) :
    p.1<6 ∧ p.2<4 := by
  rcases p with ⟨a,b⟩
  have hs : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 := by omega
  rcases hs with hs|hs|hs|hs <;>
    simp [localStem,hs,Prod.mk.injEq] at h <;> omega

theorem stems_finite (u v : Fin 4) (hd : u≠v) (p : Nat×Nat)
    (hu : p∈localStem u) (hv : p∈localStem v) : p=(2,2) := by
  have hb := stem_bounds u p hu
  exact bounded_stems_finite u v ⟨p.1,hb.1⟩ ⟨p.2,hb.2⟩ hd hu hv

theorem stem_block_bounds {u : Port} {p : Nat×Nat} (h : p∈stem u) :
    6*u.block≤p.1 ∧ p.1<6*u.block+6 ∧ p.2≤3 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have hb := stem_bounds u.side a ha
  simp
  omega

theorem stems_disjoint_blocks {u v : Port} {p : Nat×Nat}
    (hd : u.block≠v.block) (hu : p∈stem u) : ¬p∈stem v := by
  intro hv
  have a := stem_block_bounds hu
  have b := stem_block_bounds hv
  omega

theorem stems_same_block {u v : Port} {p : Nat×Nat}
    (hd : u≠v) (he : u.block=v.block) (hu : p∈stem u) (hv : p∈stem v) :
    p=(6*u.block+2,2) := by
  have hs : u.side≠v.side := by
    intro h
    apply hd
    cases u; cases v; simp_all
  obtain ⟨a,ha,hpa⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,hpb⟩ := List.mem_map.mp hv
  have hab : a=b := by
    have h := hpa.trans hpb.symm
    rw [he] at h
    cases a; cases b; simp at h
    apply Prod.ext <;> omega
  subst b
  have hcenter := stems_finite u.side v.side hs a ha hb
  subst a
  exact hpa.symm

theorem stem_top_local (s : Fin 4) (p : Nat×Nat) (h : p∈localStem s) (hy : p.2=3) :
    p=(offset s,3) := by
  rcases p with ⟨a,b⟩
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 := by omega
  rcases hs with hs|hs|hs|hs <;>
    simp [localStem,hs,offset,Prod.mk.injEq] at h hy ⊢ <;> omega

theorem stem_top {u : Port} {p : Nat×Nat} (h : p∈stem u) (hy : p.2=3) :
    p=(x u,3) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have ht := stem_top_local u.side a ha hy
  subst a
  rfl

theorem stem_no_horizontal {b : Nat} {w : Wire b} {u : Port} {p : Nat×Nat}
    (hs : p∈stem u) : ¬ H w p := by
  intro hh
  have hr := (row_bounds w).1
  have hb := (stem_block_bounds hs).2.2
  have he := hh.1
  omega

theorem stem_vertical_meet {b : Nat} {w : Wire b} {u : Port} {p : Nat×Nat}
    (hs : p∈stem u) (hv : V w p) : (u=w.lo ∨ u=w.hi) ∧ p=(x u,3) := by
  have hy : p.2=3 := by
    have h1 := (stem_block_bounds hs).2.2
    have h2 := hv.2.1
    omega
  have ht := stem_top hs hy
  refine ⟨?_,ht⟩
  rcases hv.1 with h|h
  · rw [ht] at h
    exact Or.inl (x_inj h)
  · rw [ht] at h
    exact Or.inr (x_inj h)

end HyperbolicBugma.StripLayout
