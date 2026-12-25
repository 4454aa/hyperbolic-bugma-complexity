import LockCheck

namespace HyperbolicBugma.FirstReturn
open HyperbolicBugma.Game HyperbolicBugma.LockCheck

/- The distinguished initial vertex is different from a subsequent return to
   precisely the same inventory. No transition is taken after a cut return. -/
abbrev Vertex := Option State
def outgoing (g : Geometry) (root : State) (rev : Bool) : Vertex → Except String (List Vertex)
  | v => do
    if let some s := v then
      if (cutIndex s).isSome then return []
    let s := v.getD root
    let mut out := []
    for d in [:4] do
      if v.isNone && d == (if rev then 0 else 2) then continue
      let q ← transition g s d
      if let some t := q then
        if t.status == 2 then continue
        if t.status != 0 then throw "premature victory"
        out := some t :: out
    return out

inductive Walk (next : Vertex → Except String (List Vertex)) : Vertex → Vertex → Nat → Prop where
  | nil (v) : Walk next v v 0
  | cons {u v w : Vertex} {xs : List Vertex} {n : Nat} :
      next u = .ok xs → v ∈ xs → Walk next v w n → Walk next u w (n+1)

structure Label where
  vertex : Vertex
  cost : Nat
  parent : Vertex
  deriving DecidableEq, Inhabited

def lookup (ls : List Label) (v : Vertex) : Option Label :=
  ls.find? (fun a => decide (a.vertex=v))

theorem lookup_mem {ls : List Label} {v : Vertex} {a : Label}
    (h : lookup ls v = some a) : a ∈ ls ∧ a.vertex = v := by
  induction ls with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    by_cases he : x.vertex=v
    · simp [lookup,he] at h
      subst a
      exact ⟨by simp,he⟩
    · have h' : lookup xs v = some a := by simpa [lookup,he] using h
      obtain ⟨hm,hv⟩ := ih h'
      exact ⟨by simp [hm],hv⟩

def checkEdge (ls : List Label) (a : Label) (v : Vertex) : Bool :=
  match lookup ls v with
  | some b => decide (b.cost ≤ a.cost+1)
  | none => false

def closed (next : Vertex → Except String (List Vertex)) (ls : List Label) : Bool :=
  ls.all fun a => match next a.vertex with
    | .ok vs => vs.all (checkEdge ls a)
    | .error _ => false

theorem step_bound {next : Vertex → Except String (List Vertex)} {ls : List Label}
    (hc : closed next ls = true) {u v : Vertex} {a : Label} {xs : List Vertex}
    (ha : lookup ls u = some a) (he : next u = .ok xs) (hv : v ∈ xs) :
    ∃ b, lookup ls v = some b ∧ b.cost ≤ a.cost+1 := by
  obtain ⟨hm,hu⟩ := lookup_mem ha
  have h := List.all_eq_true.mp hc a hm
  rw [hu,he] at h
  have h' := List.all_eq_true.mp h v hv
  cases hb : lookup ls v with
  | none => simp [checkEdge,hb] at h'
  | some b =>
    exact ⟨b,rfl,by simpa [checkEdge,hb] using h'⟩

theorem walk_bound {next : Vertex → Except String (List Vertex)} {ls : List Label}
    (hc : closed next ls = true) {u v : Vertex} {n : Nat} (w : Walk next u v n)
    {a : Label} (ha : lookup ls u = some a) :
    ∃ b, lookup ls v = some b ∧ b.cost ≤ a.cost+n := by
  induction w generalizing a with
  | nil => exact ⟨a,ha,by omega⟩
  | cons he hv _ ih =>
    obtain ⟨b,hb,hb'⟩ := step_bound hc ha he hv
    obtain ⟨d,hd,hd'⟩ := ih hb
    exact ⟨d,hd,by omega⟩

def checkParent (next : Vertex → Except String (List Vertex)) (ls : List Label) (a : Label) : Bool :=
  if a.vertex.isNone then a.cost == 0 else
  match lookup ls a.parent, next a.parent with
    | some p, .ok vs => (p.cost+1 == a.cost) && vs.contains a.vertex
    | _, _ => false

def parents (next : Vertex → Except String (List Vertex)) (ls : List Label) : Bool :=
  ls.all (checkParent next ls)

theorem walk_append {next : Vertex → Except String (List Vertex)} {u v w : Vertex}
    {n m : Nat} (a : Walk next u v n) (b : Walk next v w m) :
    Walk next u w (n+m) := by
  induction a with
  | nil => simpa using b
  | cons he hv _ ih =>
    have h := Walk.cons he hv (ih b)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem parent_witness {next : Vertex → Except String (List Vertex)} {ls : List Label}
    (hp : parents next ls = true) {a : Label} (ha : a ∈ ls) :
    Walk next none a.vertex a.cost := by
  let Q := fun n => ∀ a : Label, a ∈ ls → a.cost=n → Walk next none a.vertex n
  have H : ∀ n, Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha hn
      have h := List.all_eq_true.mp hp a ha
      cases hv : a.vertex with
      | none =>
        have h0 : a.cost=0 := by simpa [checkParent,hv] using h
        simp [hv,← hn,h0]
        exact Walk.nil _
      | some s =>
        cases hl : lookup ls a.parent with
        | none => simp [checkParent,hv,hl] at h
        | some p =>
          cases he : next a.parent with
          | error e => simp [checkParent,hv,hl,he] at h
          | ok vs =>
            have h' : p.cost+1=a.cost ∧ a.vertex ∈ vs := by
              simpa [checkParent,hv,hl,he] using h
            obtain ⟨hm,hv'⟩ := lookup_mem hl
            have w := ih p.cost (by omega) p hm rfl
            have single : Walk next a.parent a.vertex 1 := Walk.cons he h'.2 (Walk.nil _)
            rw [hv'] at w
            have ww := walk_append w single
            simpa [h'.1,hn,hv] using ww
  exact H a.cost a ha rfl

/-- BFS is just a certificate generator; no faith in its queue discipline
    or stopping rule is needed for the theorem below. -/
def generate (next : Vertex → Except String (List Vertex)) : Except String (List Label) := do
  let mut queue : Array Label := #[⟨none,0,none⟩]
  let mut seen : List Vertex := [none]
  let mut processed := 0
  for i in [:1500] do
    if i≥queue.size then break
    let a := queue[i]!
    let ns ← next a.vertex
    for v in ns do
      if !seen.any (fun u => decide (u=v)) then
        seen := v::seen
        queue := queue.push ⟨v,a.cost+1,a.vertex⟩
    processed := processed+1
  if processed != queue.size then throw "queue exhausted"
  return queue.toList

def checkRoot (ls : List Label) : Bool := decide (lookup ls none = some ⟨none,0,none⟩)

theorem all_distances_exact {next : Vertex → Except String (List Vertex)} {ls : List Label}
    (hc : closed next ls = true) (hp : parents next ls = true) (hr : checkRoot ls = true)
    {v : Vertex} {a : Label} (ha : lookup ls v = some a) :
    Walk next none v a.cost ∧ ∀ n, Walk next none v n → a.cost ≤ n := by
  obtain ⟨hm,hv⟩ := lookup_mem ha
  constructor
  · simpa [hv] using parent_witness hp hm
  · intro n w
    have hroot : lookup ls none = some ⟨none,0,none⟩ := of_decide_eq_true hr
    obtain ⟨b,hb,hb'⟩ := walk_bound hc w hroot
    rw [ha] at hb
    cases hb
    simpa using hb'


/-- On a forward return we decode the new inventory and check that reinsertion
    at every port belongs to the finite inventory invariant. -/
def returnSeed (r : Seed) (s : State) : Option Seed := do
  let j ← cutIndex s
  if j == r.atPort then return ⟨r.b,r.t,j,s⟩
  if j != (r.atPort ^^^ 2) || r.atPort/2 != (if r.atPort%2=0 then r.b else r.t) ||
      (r.atPort%2=1 && r.b != 1) then none
  else return ⟨if r.atPort%2=0 then 1-r.b else r.b,
               if r.atPort%2=1 then 1-r.t else r.t,j,s⟩

def returnOK (r : Seed) (root : State) (rev : Bool) (a : Label) : Bool :=
  match a.vertex with
  | none => true
  | some s =>
    match cutIndex s with
    | none => true
    | some j =>
      if rev then decide (s=root) else
      match returnSeed r s with
      | none => false
      | some t =>
        containsSeed t &&
        (List.range 4).all (fun k => match replant s j k with
          | none => false
          | some st => containsSeed ⟨t.b,t.t,k,st⟩) &&
        (j==r.atPort || (expectedMinima[slot r]! != 1000000 &&
          expectedMinima[slot r]! ≤ a.cost))

def certified (g : Geometry) (r : Seed) (root : State) (rev : Bool) (ls : List Label) : Bool :=
  let next := outgoing g root rev
  checkRoot ls && closed next ls && parents next ls && ls.all (returnOK r root rev)

theorem certified_return {g : Geometry} {r : Seed} {root : State} {rev : Bool} {ls : List Label}
    (h : certified g r root rev ls = true) {s : State} {n : Nat}
    (w : Walk (outgoing g root rev) none (some s) n) :
    ∃ a, lookup ls (some s) = some a ∧ a.cost ≤ n ∧
      returnOK r root rev a = true ∧ Walk (outgoing g root rev) none (some s) a.cost := by
  simp only [certified,Bool.and_eq_true] at h
  have hr : lookup ls none = some ⟨none,0,none⟩ := of_decide_eq_true h.1.1.1
  obtain ⟨a,ha,hcost⟩ := walk_bound h.1.1.2 w hr
  obtain ⟨hm,_⟩ := lookup_mem ha
  exact ⟨a,ha,by simpa using hcost,List.all_eq_true.mp h.2 a hm,
    (all_distances_exact h.1.1.2 h.1.2 h.1.1.1 ha).1⟩

theorem reverse_inventory {g : Geometry} {r : Seed} {root : State} {ls : List Label}
    (h : certified g r root true ls = true) {s : State} {n j : Nat}
    (w : Walk (outgoing g root true) none (some s) n) (hj : cutIndex s = some j) :
    s=root := by
  obtain ⟨a,ha,_,hok,_⟩ := certified_return h w
  obtain ⟨_,hv⟩ := lookup_mem ha
  simpa [returnOK,hv,hj] using hok

theorem forward_inventory {g : Geometry} {r : Seed} {ls : List Label}
    (h : certified g r r.state false ls = true) {s : State} {n j : Nat}
    (w : Walk (outgoing g r.state false) none (some s) n) (hj : cutIndex s = some j) :
    ∃ t, returnSeed r s = some t ∧ containsSeed t = true ∧
      (∀ k, k < 4 → ∃ st, replant s j k = some st ∧ containsSeed ⟨t.b,t.t,k,st⟩ = true) ∧
      (j ≠ r.atPort → expectedMinima[slot r]! ≠ 1000000 ∧ expectedMinima[slot r]! ≤ n) := by
  obtain ⟨a,ha,hc,hok,_⟩ := certified_return h w
  obtain ⟨_,hv⟩ := lookup_mem ha
  cases ht : returnSeed r s with
  | none => simp [returnOK,hv,hj,ht] at hok
  | some t =>
    simp [returnOK,hv,hj,ht] at hok
    refine ⟨t,rfl,hok.1.1,?_,?_⟩
    · intro k hk
      have hh := hok.1.2 k hk
      cases hs : replant s j k with
      | none => simp [hs] at hh
      | some st => exact ⟨st,rfl,by simpa [hs] using hh⟩
    · intro hn
      rcases hok.2 with hsame | ⟨hf,hh⟩
      · exact False.elim (hn hsame)
      · exact ⟨hf,by omega⟩

def auditSeed (g : Geometry) (r : Seed) (rev : Bool) : Except String Bool := do
  let root ← if rev then match reverseSeed g r with
    | some s => pure s
    | none => throw "reverse seed"
    else pure r.state
  let ls ← generate (outgoing g root rev)
  return certified g r root rev ls

def audit : Bool :=
  match parseSweeps sweepText with
  | none => false
  | some table =>
    let g := geometry table
    seeds.all fun r => match auditSeed g r false, auditSeed g r true with
      | .ok true, .ok true => true
      | _, _ => false




def crossingTarget (r : Seed) (a : Label) : Bool :=
  match a.vertex with
  | none => false
  | some s => match returnSeed r s with
    | none => false
    | some t =>
      t.atPort != r.atPort && a.cost == expectedMinima[slot r]! &&
      clean.any (fun x => decide (x=t))

def checkClean (g : Geometry) (r : Seed) : Bool :=
  if expectedMinima[slot r]! == 1000000 then true else
  match generate (outgoing g r.state false) with
  | .error _ => false
  | .ok ls => certified g r r.state false ls && ls.any (crossingTarget r)

def cleanAudit : Bool := match parseSweeps sweepText with
  | none => false
  | some table => clean.all (checkClean (geometry table))


theorem checked_cross_witness {g : Geometry} {r : Seed}
    (hf : expectedMinima[slot r]! ≠ 1000000) (h : checkClean g r = true) :
    ∃ s t, returnSeed r s = some t ∧ t.atPort ≠ r.atPort ∧ t ∈ clean ∧
      Walk (outgoing g r.state false) none (some s) expectedMinima[slot r]! := by
  unfold checkClean at h
  simp [hf] at h
  split at h
  next => contradiction
  next ls he =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc,hw⟩ := h
    obtain ⟨a,ha,hat⟩ := List.any_eq_true.mp hw
    cases hv : a.vertex with
    | none => simp [crossingTarget,hv] at hat
    | some s =>
      cases ht : returnSeed r s with
      | none => simp [crossingTarget,hv,ht] at hat
      | some t =>
        simp only [crossingTarget,hv,ht,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hat
        obtain ⟨⟨hn,hd⟩,hm⟩ := hat
        obtain ⟨x,hx,heq⟩ := List.any_eq_true.mp hm
        have hxt : x=t := of_decide_eq_true heq
        subst x
        have hc' : parents (outgoing g r.state false) ls = true := by
          simp only [certified,Bool.and_eq_true] at hc
          exact hc.1.2
        have w := parent_witness hc' ha
        exact ⟨s,t,ht,hn,hx,by simpa [hv,hd] using w⟩

end HyperbolicBugma.FirstReturn
