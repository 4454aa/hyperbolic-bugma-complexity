import Std

namespace HyperbolicBugma.Segments
variable {S : Type}

/-- Input-indexed stable transitions (the action index can be incorporated
    in the relation) and paths, with exact action length. -/
inductive Path (step : S → S → Prop) : S → S → Nat → Prop where
  | nil (s) : Path step s s 0
  | cons {s u t : S} {n : Nat} : step s u → Path step u t n → Path step s t (n+1)

/-- A nonempty path up to the first later cut visit.  The starting state
    need not be a cut in order to permit the inductive decomposition. -/
inductive First (step : S → S → Prop) (cut : S → Prop) : S → S → Nat → Prop where
  | hit {s t : S} : step s t → cut t → First step cut s t 1
  | extend {s u t : S} {n : Nat} :
      step s u → ¬cut u → First step cut u t n → First step cut s t (n+1)

inductive Visits (step : S → S → Prop) (cut : S → Prop) : S → S → Nat → Prop where
  | nil (s) : cut s → Visits step cut s s 0
  | cons {s u t : S} {m n : Nat} :
      First step cut s u m → Visits step cut u t n → Visits step cut s t (m+n)

theorem first_end {step : S → S → Prop} {cut : S → Prop}
    {s t : S} {n : Nat} (p : First step cut s t n) : cut t := by
  induction p with
  | hit _ hc => exact hc
  | extend _ _ _ ih => exact ih

theorem first_nonempty {step : S → S → Prop} {cut : S → Prop}
    {s t : S} {n : Nat} (p : First step cut s t n) : 0<n := by cases p <;> omega

theorem first_path {step : S → S → Prop} {cut : S → Prop}
    {s t : S} {n : Nat} (p : First step cut s t n) : Path step s t n := by
  induction p with
  | hit h _ => exact Path.cons h (Path.nil _)
  | extend h _ _ ih => exact Path.cons h ih

theorem path_append {step : S → S → Prop} {s u t : S} {m n : Nat}
    (p : Path step s u m) (q : Path step u t n) : Path step s t (m+n) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
    have h' := Path.cons h (ih q)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

theorem visits_path {step : S → S → Prop} {cut : S → Prop}
    {s t : S} {n : Nat} (v : Visits step cut s t n) : Path step s t n := by
  induction v with
  | nil => exact Path.nil _
  | cons p _ ih => exact path_append (first_path p) ih

/-- Every successful finite input trace terminating on a cut can be split
    at its first-return events with no loss of steps. The proof is independent
    of how long a local visit takes, and permits a return to the same cut. -/
theorem factor_at_cuts {step : S → S → Prop} {cut : S → Prop}
    {s t : S} {n : Nat} (p : Path step s t n) (ht : cut t) :
    Visits step cut s t n := by
  classical
  induction p with
  | nil => exact Visits.nil _ ht
  | @cons s u t n h p ih =>
    have vv := ih ht
    by_cases hu : cut u
    · have hh := Visits.cons (First.hit h hu) vv
      simpa [Nat.add_comm] using hh
    · cases vv with
      | nil hcu => exact False.elim (hu ht)
      | @cons m v w k l f rest =>
        have hh := Visits.cons (First.extend h hu f) rest
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- An abstract system with nonnegative weights. -/
inductive WPath {A : Type} (edge : A → A → Nat → Prop) : A → A → Nat → Prop where
  | nil (a) : WPath edge a a 0
  | cons {a b c : A} {m n : Nat} :
    edge a b m → WPath edge b c n → WPath edge a c (m+n)

theorem wpath_append {A : Type} {edge : A → A → Nat → Prop}
    {a b c : A} {m n : Nat}
    (p : WPath edge a b m) (q : WPath edge b c n) : WPath edge a c (m+n) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa [Nat.add_assoc] using WPath.cons h (ih q)

/-- The minimal hypothesis used in the physical-to-abstract projection:
    each first-return segment projects to a possibly empty weighted walk.
    No hypothesis about whole winning paths or their optimality is made. -/
theorem project_visits {A : Type} {step : S → S → Prop} {cut : S → Prop}
    {edge : A → A → Nat → Prop} (f : S → A)
    (localProjection : ∀ {s t n}, First step cut s t n →
      ∃ c, WPath edge (f s) (f t) c ∧ c≤n)
    {s t : S} {n : Nat} (p : Visits step cut s t n) :
    ∃ c, WPath edge (f s) (f t) c ∧ c≤n := by
  induction p with
  | nil => exact ⟨0,WPath.nil _,by omega⟩
  | cons f' _ ih =>
    obtain ⟨a,ha,ha'⟩ := localProjection f'
    obtain ⟨b,hb,hb'⟩ := ih
    exact ⟨a+b,wpath_append ha hb,by omega⟩

/-- A clean physical invariant and local witnesses, one per abstract edge,
    suffice to realize the desired cost without searching all inventories. -/
theorem lift_clean {A : Type} {step : S → S → Prop}
    {edge : A → A → Nat → Prop} (f : S → A) (clean : S → Prop)
    (localLift : ∀ {s b c}, clean s → edge (f s) b c →
      ∃ t, clean t ∧ f t=b ∧ Path step s t c)
    {s : S} {a b : A} {n : Nat} (p : WPath edge a b n)
    (hs : clean s) (ha : f s=a) :
    ∃ t, clean t ∧ f t=b ∧ Path step s t n := by
  induction p generalizing s with
  | nil => exact ⟨s,hs,ha,Path.nil _⟩
  | cons h _ ih =>
    rw [← ha] at h
    obtain ⟨u,hu,hfu,hes⟩ := localLift hs h
    obtain ⟨t,ht,hft,hut⟩ := ih hu hfu
    exact ⟨t,ht,hft,path_append hes hut⟩



/-- Cost-preserving lifting plus a lower-cost projection of actual visits
    imply an exact physical optimum, even when dirty local inventory states
    are included in the projected graph. -/
theorem physical_optimum {A : Type} {step : S → S → Prop} {cut : S → Prop}
    {edge : A → A → Nat → Prop} (f : S → A) (clean : S → Prop) (goal : S → Prop)
    (localProjection : ∀ {s t n}, First step cut s t n →
      ∃ c, WPath edge (f s) (f t) c ∧ c≤n)
    (localLift : ∀ {s b c}, clean s → edge (f s) b c →
      ∃ t, clean t ∧ f t=b ∧ Path step s t c)
    {s : S} {b : A} {k : Nat}
    (hs : clean s)
    (endProject : ∀ t, goal t → cut t ∧ f t=b)
    (endLift : ∀ t, clean t → f t=b → goal t)
    (w : WPath edge (f s) b k)
    (lower : ∀ n, WPath edge (f s) b n → k≤n) :
    (∃ t, goal t ∧ Path step s t k) ∧
      ∀ t n, goal t → Path step s t n → k≤n := by
  constructor
  · obtain ⟨t,hc,hf,hp⟩ := lift_clean f clean localLift w hs rfl
    exact ⟨t,endLift t hc hf,hp⟩
  · intro t n hg hp
    obtain ⟨ht,hf⟩ := endProject t hg
    obtain ⟨c,hc,hcn⟩ := project_visits f localProjection (factor_at_cuts hp ht)
    rw [hf] at hc
    exact Nat.le_trans (lower c hc) hcn

end HyperbolicBugma.Segments
