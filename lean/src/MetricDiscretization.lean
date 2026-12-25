import DescentRouting

namespace HyperbolicBugma.MetricDiscretization

/-- We use only metric comparisons at integer multiples of the fixed
    neighboring-center distance t. This interface requires ordinary
    metric laws, not the existence of a routed strip. -/
structure Metric (P : Type) where
  within : P→P→Nat→Prop
  self : ∀ p, within p p 0
  symm : ∀ {p q k}, within p q k→within q p k
  triangle : ∀ {p q r k l}, within p q k→within q r l→within p r (k+l)
  mono : ∀ {p q k l}, k≤l→within p q k→within p q l

def Far {P : Type} (M : Metric P) (p q : P) (n : Nat) : Prop := ¬M.within p q n

theorem far_symm {P : Type} {M : Metric P} {p q : P} {n : Nat}
    (h : Far M p q n) : Far M q p n := fun hq=>h (M.symm hq)

/-- The standard local geometry facts used by the original argument:
    four neighbors, a nearest center within one center-distance, a strict
    distance ordering (to any fixed center), and the Voronoi half-plane
    implication. The last says that another tile center cannot be inside
    all the inward bisector half-planes of the current tile.
    Finite metric balls have a uniform cardinality bound at radius three.
    No long route, matching, or noninterference conclusion is assumed. -/
structure Tiling {P : Type} (M : Metric P) (C : Type) where
  center : C→P
  neighbors : C→List C
  neighbor_bound : ∀ c, (neighbors c).length≤4
  adj : C→C→Bool
  adj_spec : ∀ a b, adj a b=true ↔ b∈neighbors a
  edge_near : ∀ a b, adj a b=true→M.within (center a) (center b) 1
  closest : P→C
  closest_near : ∀ p, M.within (center (closest p)) p 1
  closer : C→C→C→Bool
  closer_trans : ∀ t {a b c}, closer t a b=true→closer t b c=true→closer t a c=true
  closer_irrefl : ∀ t a, closer t a a=false
  closer_ball : ∀ t a b k, closer t a b=true→
      M.within (center b) (center t) k→M.within (center a) (center t) k
  voronoi : ∀ t v, (∀ u∈neighbors v, closer t u v=false)→t=v
  ball : C→Nat→List C
  ball_spec : ∀ t v k, v∈ball t k ↔ M.within (center v) (center t) k
  ballCount : Nat
  ball_bound : ∀ t, (ball t 3).length≤ballCount

/-- The Voronoi half-plane characterization yields a strictly improving
    neighbor unless one has already reached the target center. -/
theorem improving_neighbor {P C : Type} {M : Metric P} (T : Tiling M C)
    {t v : C} (h : v≠t) :
    ∃ u, T.adj v u=true ∧ T.closer t u v=true := by
  classical
  by_cases he : ∃ u, u∈T.neighbors v ∧ T.closer t u v=true
  · obtain ⟨u,hu,hc⟩ := he
    exact ⟨u,(T.adj_spec v u).mpr hu,hc⟩
  · have hw : ∀ u∈T.neighbors v, T.closer t u v=false := by
      intro u hu
      cases hh : T.closer t u v
      · rfl
      · exact False.elim (he ⟨u,hu,hh⟩)
    exact False.elim (h (T.voronoi t v hw).symm)

/-- A finite walk with all of its actual vertices, not just endpoints. -/
inductive Route {A : Type} (edge : A→A→Prop) : A→A→List A→Prop where
  | single (a) : Route edge a a [a]
  | cons {a b c : A} {xs : List A} : edge a b→Route edge b c xs→Route edge a c (a::xs)

theorem route_start {A : Type} {edge : A→A→Prop} {a b : A} {xs : List A}
    (r : Route edge a b xs) : a∈xs := by cases r <;> simp

theorem route_end {A : Type} {edge : A→A→Prop} {a b : A} {xs : List A}
    (r : Route edge a b xs) : b∈xs := by induction r <;> simp_all

theorem route_append {A : Type} {edge : A→A→Prop} {a b c : A} {xs ys : List A}
    (r : Route edge a b xs) (s : Route edge b c ys) :
    ∃ zs, Route edge a c zs ∧ zs.length+1=xs.length+ys.length ∧
      ∀ z, z∈zs→z∈xs∨z∈ys := by
  induction r with
  | single a => exact ⟨ys,s,by simp; omega,fun z hz=>Or.inr hz⟩
  | @cons a b c' xs h r ih =>
    obtain ⟨zs,hz,hl,hm⟩ := ih s
    refine ⟨a::zs,Route.cons h hz,by simp; omega,?_⟩
    intro z hz'
    rcases List.mem_cons.mp hz' with rfl|hz'
    · exact Or.inl (by simp)
    · rcases hm z hz' with h1|h2
      · exact Or.inl (by simp [h1])
      · exact Or.inr h2

theorem finite_path_route {C : Type} {vertices : List C} {adj : C→C→Bool}
    {a t : C} {xs : List C} (h : FiniteRouting.Path vertices adj a xs)
    (ht : xs.getLast?=some t) :
    Route (fun a b=>adj a b=true) a t xs ∧ ∀ v, v∈xs→v∈vertices := by
  induction h with
  | @nil a ha =>
    simp at ht
    subst t
    exact ⟨Route.single _,by simp [ha]⟩
  | @cons a b xs ha he hp ih =>
    have hn : xs≠[] := by
      intro h
      rw [h] at hp
      cases hp
    have ht' : xs.getLast?=some t := by
      cases xs with
      | nil => contradiction
      | cons a xs => simpa using ht
    obtain ⟨hroute,hm⟩ := ih ht'
    refine ⟨Route.cons he hroute,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ha
    · exact hm v hv

/-- Discretize two samples at distance at most t. The selected nearest
    centers are at most 3t apart; exact descent stays inside the same
    target ball. Every selected center is at most 4t from the next
    continuous sample. The chain length is uniformly bounded by the
    radius-3 ball count. -/
theorem sample_segment {P C : Type} [DecidableEq C] {M : Metric P}
    (T : Tiling M C) {p q : P} (hpq : M.within p q 1) :
    ∃ xs, Route (fun a b=>T.adj a b=true) (T.closest p) (T.closest q) xs ∧
      xs.length≤T.ballCount+1 ∧
      ∀ v∈xs, M.within (T.center v) q 4 := by
  let a:=T.closest p
  let b:=T.closest q
  have hab : M.within (T.center a) (T.center b) 3 :=
    M.triangle (T.closest_near p) (M.triangle hpq (M.symm (T.closest_near q)))
  have ha : a∈T.ball b 3 := (T.ball_spec b a 3).mpr hab
  have hstep : ∀ v, v∈T.ball b 3→v≠b→
      ∃ u,u∈T.ball b 3 ∧ T.adj v u=true ∧ T.closer b u v=true := by
    intro v hv hne
    obtain ⟨u,hu,hclose⟩ := improving_neighbor T hne
    exact ⟨u,(T.ball_spec b u 3).mpr
      (T.closer_ball b u v 3 hclose ((T.ball_spec b v 3).mp hv)),hu,hclose⟩
  obtain ⟨n,hn,hpath⟩ := DescentRouting.finite_descent
    (ls:=T.ball b 3) (adj:=T.adj) (closer:=T.closer b) (target:=b)
    (fun h1 h2=>T.closer_trans b h1 h2) (T.closer_irrefl b) hstep ha
  obtain ⟨xs,hxs,hlen,hlast⟩ := DescentRouting.path_to_enumeration hpath
  obtain ⟨hroute,hm⟩ := finite_path_route hxs hlast
  refine ⟨xs,hroute,by have hh:=T.ball_bound b; omega,?_⟩
  intro v hv
  exact M.triangle ((T.ball_spec b v 3).mp (hm v hv)) (T.closest_near q)

/-- Discretize an entire sample chain, using the same chosen center at
    a common sample. There is no gap from different rounding decisions.
    The number of centers is linear in the number of continuous samples,
    with a constant depending only on the tiling. -/
theorem sample_chain {P C : Type} [DecidableEq C] {M : Metric P}
    (T : Tiling M C) {p q : P} {samples : List P}
    (r : Route (fun a b=>M.within a b 1) p q samples) :
    ∃ xs, Route (fun a b=>T.adj a b=true) (T.closest p) (T.closest q) xs ∧
      xs.length≤samples.length*(T.ballCount+1) ∧
      ∀ v∈xs, ∃ z∈samples,M.within (T.center v) z 4 := by
  induction r with
  | single p =>
    refine ⟨[T.closest p],Route.single _,by simp,?_⟩
    intro v hv
    have he : v=T.closest p := by simpa using hv
    subst v
    exact ⟨p,by simp,M.mono (by decide) (T.closest_near p)⟩
  | @cons p u q samples he r ih =>
    obtain ⟨as,ha,hla,hma⟩ := sample_segment T he
    obtain ⟨bs,hb,hlb,hmb⟩ := ih
    obtain ⟨xs,hx,hl,hm⟩ := route_append ha hb
    refine ⟨xs,hx,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro v hv
      rcases hm v hv with h|h
      · exact ⟨u,by simp [route_start r],hma v h⟩
      · obtain ⟨z,hz,h⟩ := hmb v h
        exact ⟨z,by simp [hz],h⟩

/-- Open the radius-two adjacency ball around every chosen center.
    Repetitions may be removed after the construction; keeping them gives
    a simple exact upper bound and makes the argument independent of hash
    table representation. -/
def room {P C : Type} {M : Metric P} (T : Tiling M C) (c : C) : List C :=
  c::(T.neighbors c ++ (T.neighbors c).flatMap T.neighbors)

def thicken {P C : Type} {M : Metric P} (T : Tiling M C) (cs : List C) : List C :=
  cs.flatMap (room T)

theorem flatMap_length_bound {A B : Type} (f : A→List B) (xs : List A) (K : Nat)
    (h : ∀ a, (f a).length≤K) :
    (xs.flatMap f).length≤xs.length*K := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha:=h a
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem room_size {P C : Type} {M : Metric P} (T : Tiling M C) (c : C) :
    (room T c).length≤21 := by
  have ha:=T.neighbor_bound c
  have hb:=flatMap_length_bound T.neighbors (T.neighbors c) 4 T.neighbor_bound
  simp only [room,List.length_cons,List.length_append]
  omega

theorem thicken_size {P C : Type} {M : Metric P} (T : Tiling M C) (cs : List C) :
    (thicken T cs).length≤cs.length*21 :=
  flatMap_length_bound (room T) cs 21 (room_size T)

theorem room_distance {P C : Type} {M : Metric P} (T : Tiling M C) {c v : C}
    (hv : v∈room T c) : M.within (T.center v) (T.center c) 2 := by
  unfold room at hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact M.mono (by decide) (M.self _)
  · rcases List.mem_append.mp hv with hv|hv
    · exact M.mono (by decide) (M.symm (T.edge_near c v ((T.adj_spec c v).mpr hv)))
    · obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
      exact M.triangle (M.symm (T.edge_near u v ((T.adj_spec u v).mpr hv)))
        (M.symm (T.edge_near c u ((T.adj_spec c u).mpr hu)))

theorem thickened_near {P C : Type} {M : Metric P} (T : Tiling M C)
    {cs : List C} {samples : List P}
    (h : ∀ v∈cs, ∃ z∈samples,M.within (T.center v) z 4) :
    ∀ c∈thicken T cs, ∃ z∈samples,M.within (T.center c) z 6 := by
  intro c hc
  obtain ⟨v,hv,hcv⟩ := List.mem_flatMap.mp hc
  obtain ⟨z,hz,hn⟩ := h v hv
  exact ⟨z,hz,M.triangle (room_distance T hcv) hn⟩

/-- The exact separation budget: curves at least 40t apart, each
    discretized center at most 4t away and each room cell another 2t
    away, cannot acquire unintended proximity within 20t. -/
theorem thickened_isolation {P C : Type} {M : Metric P} (T : Tiling M C)
    {A B : List C} {U V : List P}
    (hA : ∀ v∈A, ∃ z∈U,M.within (T.center v) z 4)
    (hB : ∀ v∈B, ∃ z∈V,M.within (T.center v) z 4)
    (sep : ∀ p∈U,∀ q∈V,Far M p q 39) :
    ∀ a∈thicken T A,∀ b∈thicken T B,Far M (T.center a) (T.center b) 20 := by
  intro a ha b hb hd
  obtain ⟨p,hp,hpa⟩ := thickened_near T hA a ha
  obtain ⟨q,hq,hbq⟩ := thickened_near T hB b hb
  exact sep p hp q hq
    (M.mono (by decide) (M.triangle (M.symm hpa) (M.triangle hd hbq)))

/-- Radial barriers follow directly from the metric triangle inequality.
    Used for protected inner frames and noninterfering outer boxes. -/
theorem radial_separation {P : Type} {M : Metric P} {o x y : P} {R r d : Nat}
    (hx : Far M x o R) (hy : M.within y o r) (h : d+r≤R) :
    Far M x y d := fun hxy=>hx (M.mono h (M.triangle hxy hy))

end HyperbolicBugma.MetricDiscretization
