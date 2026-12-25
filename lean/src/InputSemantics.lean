import FirstReturnCore
namespace HyperbolicBugma.FirstReturn
open HyperbolicBugma.Game HyperbolicBugma.LockCheck
def action (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (d : Nat) : Except String (List Vertex) := do
  if v.isNone && d == (if rev then 0 else 2) then return []
  let q ← transition g (v.getD root) d
  if let some t := q then
    if t.status == 2 then return []
    if t.status != 0 then throw "premature victory"
    return [some t]
  return []

def collect (g : Geometry) (root : State) (rev : Bool) (v : Vertex) : List Nat → List Vertex → Except String (List Vertex)
  | [], acc => .ok acc
  | d::ds, acc => do
    let x ← action g root rev v d
    collect g root rev v ds (x++acc)

def body (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (d : Nat) (acc : List Vertex) : Except String (ForInStep (List Vertex)) := do
  if v.isNone && d == (if rev then 0 else 2) then return .yield acc
  let q ← transition g (v.getD root) d
  if let some t := q then
    if t.status == 2 then return .yield acc
    if t.status != 0 then throw "premature victory"
    return .yield (some t :: acc)
  return .yield acc

theorem body_eq (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (d : Nat) (acc : List Vertex) :
    body g root rev v d acc = (fun x => ForInStep.yield (x++acc)) <$> action g root rev v d := by
  by_cases hs : (v.isNone && d == (if rev then 0 else 2)) = true
  · simp only [body,action,hs,if_true]
    rfl
  · simp only [body,action,hs,if_false]
    cases h : transition g (v.getD root) d with
    | error e => rfl
    | ok q =>
      cases q with
      | none => rfl
      | some t =>
        by_cases h2 : t.status=2 <;> by_cases h0 : t.status=0 <;> simp [bind,Except.bind,Functor.map,Except.map,h2,h0] <;> rfl

theorem for_collect (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (ds : List Nat) (acc : List Vertex) :
    forIn ds acc (body g root rev v) = collect g root rev v ds acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forIn_cons,body_eq,collect]
    cases h : action g root rev v d with
    | error e => rfl
    | ok x => exact ih (x++acc)

theorem outgoing_eq (g : Geometry) (root : State) (rev : Bool) (v : Vertex) :
    outgoing g root rev v =
      (if v.any (fun s => (cutIndex s).isSome) then .ok []
       else collect g root rev v [0,1,2,3] []) := by
  have H : List.range' 0 4 = [0,1,2,3] := by decide
  cases v with
  | none =>
    simpa [outgoing,body,H,Std.Range.forIn'] using for_collect g root rev none [0,1,2,3] []
  | some s =>
    by_cases h : (cutIndex s).isSome
    · simp [outgoing,h]; rfl
    · simpa [outgoing,body,H,h,Std.Range.forIn'] using for_collect g root rev (some s) [0,1,2,3] []



theorem collect_members {g : Geometry} {root : State} {rev : Bool} {v : Vertex}
    {ds : List Nat} {acc out : List Vertex}
    (h : collect g root rev v ds acc = .ok out) (w : Vertex) :
    w ∈ out ↔ w ∈ acc ∨ ∃ d, d ∈ ds ∧ ∃ xs, action g root rev v d = .ok xs ∧ w ∈ xs := by
  induction ds generalizing acc with
  | nil =>
    simp [collect] at h
    subst out
    simp
  | cons d ds ih =>
    cases hd : action g root rev v d with
    | error e => simp [collect,hd,bind,Except.bind] at h
    | ok xs =>
      have h' : collect g root rev v ds (xs++acc) = .ok out := by
        simpa [collect,hd,bind,Except.bind] using h
      rw [ih h']
      simp only [List.mem_append,List.mem_cons]
      constructor
      · intro hh
        rcases hh with (hx|ha)|⟨e,he,ys,hy,hw⟩
        · exact Or.inr ⟨d,Or.inl rfl,xs,hd,hx⟩
        · exact Or.inl ha
        · exact Or.inr ⟨e,Or.inr he,ys,hy,hw⟩
      · intro hh
        rcases hh with ha|⟨e,he,ys,hy,hw⟩
        · exact Or.inl (Or.inr ha)
        · rcases he with he|he
          · subst e
            rw [hd] at hy
            cases hy
            exact Or.inl (Or.inl hw)
          · exact Or.inr ⟨e,he,ys,hy,hw⟩

theorem collect_success {g : Geometry} {root : State} {rev : Bool} {v : Vertex}
    {ds : List Nat} {acc out : List Vertex}
    (h : collect g root rev v ds acc = .ok out) {d : Nat} (hd : d ∈ ds) :
    ∃ xs, action g root rev v d = .ok xs := by
  induction ds generalizing acc with
  | nil => simp at hd
  | cons e es ih =>
    cases he : action g root rev v e with
    | error err => simp [collect,he,bind,Except.bind] at h
    | ok xs =>
      have h' : collect g root rev v es (xs++acc) = .ok out := by
        simpa [collect,he,bind,Except.bind] using h
      rcases List.mem_cons.mp hd with heq|hm
      · subst d
        exact ⟨xs,he⟩
      · exact ih h' hm

theorem action_member {g : Geometry} {root : State} {rev : Bool} {v : Vertex}
    {d : Nat} {xs : List Vertex} (h : action g root rev v d = .ok xs) (w : Vertex) :
    w ∈ xs ↔ ∃ t : State, w=some t ∧
       (v.isNone && d == (if rev then 0 else 2)) = false ∧
       transition g (v.getD root) d = .ok (some t) ∧ t.status=0 := by
  by_cases hs : (v.isNone && d == (if rev then 0 else 2)) = true
  · simp [action,hs,Pure.pure,Except.pure] at h
    subst xs
    simp [hs]
  · have hs' : (v.isNone && d == (if rev then 0 else 2)) = false := by
      cases hh : (v.isNone && d == (if rev then 0 else 2)) <;> simp_all
    cases ht : transition g (v.getD root) d with
    | error e => simp [action,hs',ht,bind,Except.bind,Pure.pure,Except.pure] at h
    | ok q =>
      cases q with
      | none =>
        simp [action,hs',ht,bind,Except.bind,Pure.pure,Except.pure] at h
        subst xs
        simp [ht]
      | some t =>
        by_cases h2 : t.status=2
        · simp [action,hs',ht,h2,bind,Except.bind,Pure.pure,Except.pure] at h
          subst xs
          constructor
          · simp
          · rintro ⟨x,_,_,hx,h0⟩
            cases hx
            omega
        · by_cases h0 : t.status=0
          · simp [action,hs',ht,h2,h0,bind,Except.bind,Pure.pure,Except.pure] at h
            subst xs
            constructor
            · intro hw
              exact ⟨t,by simpa using hw,hs',rfl,h0⟩
            · rintro ⟨x,hw,_,hx,_⟩
              cases hx
              simpa using hw
          · simp [action,hs',ht,h2,h0,bind,Except.bind,Pure.pure,Except.pure,throw,MonadExceptOf.throw] at h

/-- Every legal living action of the pure interpreter, except the initial
    outside step or moves beyond the first returned cut, occurs in the graph.
    Conversely every edge has an actual direction with precisely this result. -/
theorem physical_edges {g : Geometry} {root : State} {rev : Bool} {v : Vertex}
    {vs : List Vertex} (h : outgoing g root rev v = .ok vs) (w : Vertex) :
    w ∈ vs ↔ (v.any (fun s => (cutIndex s).isSome))=false ∧ ∃ d t,
      d<4 ∧ w=some t ∧ (v.isNone && d == (if rev then 0 else 2))=false ∧
      transition g (v.getD root) d = .ok (some t) ∧ t.status=0 := by
  rw [outgoing_eq] at h
  by_cases hv : (v.any (fun s => (cutIndex s).isSome))=true
  · simp [hv] at h
    subst vs
    simp [hv]
  · have hv' : (v.any (fun s => (cutIndex s).isSome))=false := by
      cases hh : (v.any (fun s => (cutIndex s).isSome)) <;> simp_all
    simp [hv'] at h
    rw [collect_members h]
    simp only [List.not_mem_nil,false_or,hv',true_and]
    constructor
    · rintro ⟨d,hd,xs,hx,hw⟩
      obtain ⟨t,he,hsk,ht,hst⟩ := (action_member hx w).mp hw
      have hd' : d<4 := by simp at hd; omega
      exact ⟨d,t,hd',he,hsk,ht,hst⟩
    · rintro ⟨d,t,hd,he,hsk,ht,hst⟩
      have hd' : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
      obtain ⟨xs,hx⟩ := collect_success h hd'
      exact ⟨d,hd',xs,hx,(action_member hx w).mpr ⟨t,he,hsk,ht,hst⟩⟩



theorem reachable_next_ok {next : Vertex → Except String (List Vertex)} {ls : List Label}
    (hc : closed next ls = true) (hr : checkRoot ls = true)
    {v : Vertex} {n : Nat} (w : Walk next none v n) :
    ∃ vs, next v = .ok vs := by
  have hroot : lookup ls none = some ⟨none,0,none⟩ := of_decide_eq_true hr
  obtain ⟨a,ha,_⟩ := walk_bound hc w hroot
  obtain ⟨hm,hv⟩ := lookup_mem ha
  have h := List.all_eq_true.mp hc a hm
  rw [hv] at h
  cases he : next v with
  | error e => simp [he] at h
  | ok vs => exact ⟨vs,rfl⟩

/-- The first-return semantics written directly in terms of single input
    directions rather than the enumerated graph. -/
inductive InputRun (g : Geometry) (root : State) (rev : Bool) : Vertex → Nat → Prop where
  | nil : InputRun g root rev none 0
  | snoc {v : Vertex} {n d : Nat} {t : State} :
      InputRun g root rev v n →
      (v.any (fun s => (cutIndex s).isSome))=false →
      d<4 →
      (v.isNone && d == (if rev then 0 else 2))=false →
      transition g (v.getD root) d = .ok (some t) →
      t.status=0 → InputRun g root rev (some t) (n+1)

theorem input_to_walk {g : Geometry} {r : Seed} {root : State} {rev : Bool}
    {ls : List Label} (h : certified g r root rev ls = true)
    {v : Vertex} {n : Nat} (run : InputRun g root rev v n) :
    Walk (outgoing g root rev) none v n := by
  simp only [certified,Bool.and_eq_true] at h
  induction run with
  | nil => exact Walk.nil _
  | snoc run ht hd hs he h0 ih =>
    obtain ⟨vs,hv⟩ := reachable_next_ok h.1.1.2 h.1.1.1 ih
    have hm := (physical_edges hv _).mpr ⟨ht,_,_,hd,rfl,hs,he,h0⟩
    exact walk_append ih (Walk.cons hv hm (Walk.nil _))



theorem walk_to_input_aux {g : Geometry} {root : State} {rev : Bool}
    {u v : Vertex} {n : Nat} (w : Walk (outgoing g root rev) u v n)
    {m : Nat} (preRun : InputRun g root rev u m) :
    InputRun g root rev v (m+n) := by
  induction w generalizing m with
  | nil => simpa using preRun
  | cons he hm _ ih =>
    obtain ⟨ht,d,t,hd,hv,hs,htr,h0⟩ := (physical_edges he _).mp hm
    have step := InputRun.snoc preRun ht hd hs htr h0
    rw [← hv] at step
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih step

theorem walk_to_input {g : Geometry} {root : State} {rev : Bool}
    {v : Vertex} {n : Nat} (w : Walk (outgoing g root rev) none v n) :
    InputRun g root rev v n := by
  simpa using walk_to_input_aux w (InputRun.nil (g:=g) (root:=root) (rev:=rev))



theorem action_no_win {g : Geometry} {root : State} {rev : Bool} {v : Vertex}
    {d : Nat} {xs : List Vertex} (h : action g root rev v d = .ok xs)
    (hs : (v.isNone && d == (if rev then 0 else 2))=false)
    {t : State} (ht : transition g (v.getD root) d = .ok (some t)) :
    t.status=0 ∨ t.status=2 := by
  by_cases h2 : t.status=2
  · exact Or.inr h2
  · by_cases h0 : t.status=0
    · exact Or.inl h0
    · simp [action,hs,ht,h2,h0,bind,Except.bind,Pure.pure,Except.pure,throw,MonadExceptOf.throw] at h

/-- No permitted interpreter action can win prematurely before returning,
    and no such action can encounter an unmodelled geometry event. -/
theorem reachable_safe_actions {g : Geometry} {r : Seed} {root : State} {rev : Bool}
    {ls : List Label} (h : certified g r root rev ls = true)
    {v : Vertex} {n d : Nat} (run : InputRun g root rev v n)
    (hv : (v.any (fun s => (cutIndex s).isSome))=false) (hd : d<4)
    (hs : (v.isNone && d == (if rev then 0 else 2))=false) :
    ∃ q, transition g (v.getD root) d = .ok q ∧
      ∀ t, q=some t → t.status=0 ∨ t.status=2 := by
  have w := input_to_walk h run
  simp only [certified,Bool.and_eq_true] at h
  obtain ⟨vs,hvs⟩ := reachable_next_ok h.1.1.2 h.1.1.1 w
  rw [outgoing_eq] at hvs
  simp [hv] at hvs
  have hd' : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
  obtain ⟨xs,hxs⟩ := collect_success hvs hd'
  cases hq : transition g (v.getD root) d with
  | error e =>
    simp [action,hs,hq,bind,Except.bind,Pure.pure,Except.pure] at hxs
  | ok q =>
    refine ⟨q,rfl,?_⟩
    intro t ht
    cases ht
    exact action_no_win hxs hs hq

end HyperbolicBugma.FirstReturn
