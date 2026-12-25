import FullState

/-! Complete stable (nonvisual) rules of the game's default engine.
Cells use contiguous indices in the supplied open-cell order, hence the
board size is the number of open cells, not the largest disk ID. The finite
geometry oracle supplies exact adjacency, parallel transport and contact
interval ranks. Options disabling or restricting sweep pushes are not part
of the standard game. No animation state is included. -/
namespace HyperbolicBugma.FullRules
open HyperbolicBugma.FullState
open HyperbolicBugma

structure Event (n : Nat) where
  cell : Option (Fin n)
  port : Option Facing
  rank : Nat
  rankEnd : Nat
  deriving DecidableEq, Repr

structure Geometry (n : Nat) where
  step : Fin n → Facing → Option (Fin n × Facing)
  sweep : Fin n → Facing → Facing → Nat → List (Event n)
  floor : Fin n → Option (Fin 7)

/-- A ray on a genuine hyperbolic tiling cannot revisit a centre. Fuel n
thus suffices to enumerate every open centre on any straight ray. -/
def rayAux {n : Nat} (g : Geometry n) : Nat → Fin n → Facing → List (Fin n × Facing)
  | 0,_,_ => []
  | k+1,p,h =>
    match g.step p h with
    | none => []
    | some (q,hd) => (q,hd)::rayAux g k q hd

def ray {n : Nat} (g : Geometry n) (p : Fin n) (h : Facing) := rayAux g n p h

theorem rayAux_length {n : Nat} (g : Geometry n) (k : Nat) (p : Fin n) (h : Facing) :
    (rayAux g k p h).length≤k := by
  induction k generalizing p h with
  | zero => simp [rayAux]
  | succ k ih =>
    simp only [rayAux]
    cases he : g.step p h with
    | none => simp
    | some v => obtain ⟨q,hd⟩ := v
                simp [Nat.succ_le_succ (ih q hd)]

theorem ray_length {n : Nat} (g : Geometry n) (p : Fin n) (h : Facing) :
    (ray g p h).length≤n := rayAux_length g n p h

abbrev HeartEntry (n : Nat) := Fin n × Facing × Nat

def scanAux {n : Nat} (s : State n) : List (Fin n × Facing) → Option Nat → List (HeartEntry n)
  | [],_ => []
  | (q,h)::xs,color =>
    let id := idAt s q
    if !heart id || heading s q  !=  h || (color.isSome && color  !=  some (id/10)) then []
    else (q,h,id)::(if id==131 || id%10==3 then scanAux s xs (some (id/10)) else [])

def scan {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) : List (HeartEntry n) :=
  if idAt s p==1 || enemy (idAt s p) then scanAux s (ray g p (heading s p)) none else []

theorem scanAux_length {n : Nat} (s : State n) (r : List (Fin n × Facing)) (c : Option Nat) :
    (scanAux s r c).length≤r.length := by
  induction r generalizing c with
  | nil => simp [scanAux]
  | cons x xs ih =>
    obtain ⟨q,h⟩ := x
    simp only [scanAux]
    split
    · simp
    · simp only [List.length_cons]
      split
      · exact Nat.succ_le_succ (ih _)
      · simp

theorem scan_length {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) :
    (scan g s p).length≤n := by
  unfold scan
  split
  · exact Nat.le_trans (scanAux_length s _ none) (ray_length g _ _)
  · simp

def hp {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) : Nat :=
  (scan g s p).foldl (fun acc x => acc+(if x.2.2==131 then 1 else x.2.2%10)) 0

theorem hp_fold_bound {n : Nat} (xs : List (HeartEntry n)) (k : Nat) :
    xs.foldl (fun acc x => acc+(if x.2.2==131 then 1 else x.2.2%10)) k ≤ k+9*xs.length := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.length_cons]
    have H := ih (k+(if x.2.2==131 then 1 else x.2.2%10))
    have h₁ : (if x.2.2==131 then 1 else x.2.2%10)≤9 := by split <;> omega
    omega

theorem hp_bound {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) :
    hp g s p≤9*n := by
  have H := hp_fold_bound (scan g s p) 0
  have := scan_length g s p
  unfold hp
  omega

def damage {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) (purple : Bool := false) : State n :=
  let a := scan g s p
  match a.head?,a.getLast? with
  | some (_,_,first),some (q,h,id) =>
    if first==131 then s
    else if id%10>1 then writeId s q (id-1) h
    else
      let t := clear s q
      if a.length==1 then
        if purple then
          if p==s.player then {t with invincible:=1}
          else writeId t p (if idAt t p==16 then 17 else 18) (heading t p)
        else if p==s.player then
          if s.invincible==0 then {clear t p with terminal:=2} else t
        else clear t p
      else t
  | _,_ => s

def heal {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) : State n :=
  let a := scan g s p
  let id := (a.getLast?.map (fun (_,_,id) => id)).getD 101
  match a.getLast? with
  | some (q,h,_) =>
    if id != 131 && id%10<3 then writeId s q (id+1) h
    else
      match (ray g p (heading s p))[a.length]? with
      | some (r,h') => if idAt s r==0 then writeId s r (if id==131 then 131 else (id/10)*10+1) h' else s
      | none => s
  | none =>
    match (ray g p (heading s p)).head? with
    | some (r,h) => if idAt s r==0 then writeId s r 101 h else s
    | none => s

def swapColor (id : Nat) : Nat :=
  if 121≤id && id≤123 then id-10
  else if 111≤id && id≤113 then id+10 else id

def putAux {n : Nat} (skip : Bool) : List (Fin n × Facing) → List Nat → State n → State n
  | (p,h)::ps,id::ids,s =>
    if idAt s p==0 then putAux skip ps ids (writeId s p id h)
    else if skip then putAux skip ps ids s else s
  | _,_,s => s

def put {n : Nat} (g : Geometry n) (s : State n) (p : Fin n) (ids : List Nat) (skip : Bool:=false) : State n :=
  putAux skip (ray g p (heading s p)) ids s

def stackIdsAux (color : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,k => if k=0 then [] else
    let z := if color==13 then 1 else min k 3
    (if color==13 then 131 else color*10+z)::stackIdsAux color fuel (k-z)

def stackIds (k color : Nat) := stackIdsAux color k k
theorem stackIdsAux_length (color fuel k : Nat) : (stackIdsAux color fuel k).length≤fuel := by
  induction fuel generalizing k with
  | zero => simp [stackIdsAux]
  | succ f ih =>
    simp only [stackIdsAux]
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem stackIds_length (k color : Nat) : (stackIds k color).length≤k :=
  stackIdsAux_length color k k

def effectiveEnemy (id : Nat) (theme : Fin 7) : Nat :=
  if id==16 then
    match theme.val with
    | 1 => 21 | 2 => 22 | 3 => 23 | 4 => 24 | 6 => 25 | _ => 11
  else id

def changedColor (id : Nat) (right : Bool) : Nat :=
  if id<110 then id+(if right then 20 else 10)
  else if id<120 && right then id-10
  else if id≥120 && !right then id-20
  else id

def combat {n : Nat} (g : Geometry n) (s : State n) (e : Fin n) (d : Facing) : State n := Id.run do
  let p := s.player
  let k := effectiveEnemy (idAt s e) s.theme
  if k==17 || k==18 then return s
  if k==11 then return damage g (damage g s e) p
  if k==12 then return damage g (damage g (damage g s e) p) p
  if k==13 || k==14 then
    let t := heal g s e
    return damage g (if k==14 then heal g t e else t) p
  if k==21 || k==26 then return damage g s e
  if k==25 then return damage g (damage g s e true) p true
  if k==22 || k==23 then
    let a := scan g s p
    let b := scan g s e
    let x := a.map (fun (_,_,id) => id)
    let y := b.map (fun (_,_,id) => id)
    let h := (hp g s p + hp g s e)/2
    let t := (a++b).foldl (fun r (q,_,_) => clear r q) s
    if k==22 then return put g (put g t e (x.map swapColor) true) p (y.map swapColor)
    else return put g (put g t e (stackIds h ((y.head?.getD 101)/10))) p (stackIds h ((x.head?.getD 101)/10))
  if k==24 then
    let mut t := damage g s e
    let right := d.val==0 || d.val==1
    for (q,h,id) in scan g t p do
      if id==131 then break
      t := writeId t q (changedColor id right) h
    return t
  return s

def finish {n : Nat} (g : Geometry n) (s : State n) : State n := Id.run do
  let mut t := s
  let mut live := 0
  for q in List.finRange n do
    let id := idAt t q
    if !enemy id then continue
    let a := scan g t q
    if id==17 || id==18 then
      unless a.isEmpty do t := writeId t q (if id==17 then 16 else 25) (heading t q)
      live := live+1
    else if !a.isEmpty then live := live+1
    else t := clear t q
  if idAt t t.player  !=  1 then return {t with terminal:=2}
  if !(scan g t t.player).isEmpty then t := {t with invincible:=0}
  else if t.invincible==0 then return {clear t t.player with terminal:=2}
  if live==0 then return {t with terminal:=1}
  return t

abbrev Push (n : Nat) := Fin n × Fin n × Facing

def pushPlanAux {n : Nat} (g : Geometry n) (s : State n) (protect : Option (Fin n)) :
    Nat → Fin n → Facing → Option (List (Push n))
  | 0,_,_ => none
  | fuel+1,q,d => do
    let id := idAt s q
    if id==0 then return []
    if !heart id || protect==some q then none else do
      let (r,hd) ← g.step q d
      let rest ← pushPlanAux g s protect fuel r hd
      return (q,r,face ((heading s q).val+hd.val+4-d.val))::rest

def pushPlan {n : Nat} (g : Geometry n) (s : State n) (q : Fin n) (d : Facing)
    (protect : Option (Fin n):=none) :=
  pushPlanAux g s protect (n+1) q d

def commitPush {n : Nat} (s : State n) (moves : List (Push n)) : State n :=
  moves.reverse.foldl (fun t (a,b,h) => clear (writeId t b (idAt t a) h) a) s

theorem pushPlanAux_length {n : Nat} (g : Geometry n) (s : State n) (protect : Option (Fin n))
    (fuel : Nat) (q : Fin n) (d : Facing) (ps : List (Push n))
    (h : pushPlanAux g s protect fuel q d=some ps) : ps.length≤fuel := by
  induction fuel generalizing q d ps with
  | zero => simp [pushPlanAux] at h
  | succ f ih =>
    simp [pushPlanAux] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst ps; simp
    · split at h
      · contradiction
      · cases hs : g.step q d with
        | none => simp [hs] at h
        | some v =>
          obtain ⟨r,hd⟩ := v
          cases hr : pushPlanAux g s protect f r hd with
          | none => simp [hs,hr] at h
          | some rs =>
            simp [hs,hr] at h
            subst ps
            simp [Nat.succ_le_succ (ih r hd rs hr)]

def eventGroups {n : Nat} (es : List (Event n)) : List (List (Event n)) :=
  let groups := es.foldl (fun (gs : List (List (Event n))) x =>
    match gs with
    | [] => [[x]]
    | []::rest => [x]::rest
    | (a::as)::rest => if a.rank==x.rank then (x::a::as)::rest else [x]::gs) []
  groups.reverse.map List.reverse

def groupPush {n : Nat} (g : Geometry n) (s : State n) (group : List (Event n)) (a : Fin n) :
    Option (State n × List (Fin n)) := Id.run do
  let mut planned : List (Push n) := []
  let mut touched : List (Fin n) := []
  let mut moved : List (Fin n) := []
  for ev in group do
    if ev.cell==some a then continue
    let some q := ev.cell | return none
    let id := idAt s q
    if id==0 then continue
    if !heart id then return none
    let some port := ev.port | return none
    let some ps := pushPlan g s q port (some a) | return none
    let cs := ps.flatMap (fun (q,r,_) => [q,r])
    if cs.any (fun q => touched.contains q) then return none
    touched := touched ++ cs
    moved := moved ++ ps.map Prod.fst
    planned := planned ++ ps.reverse
  let mut t := s
  for (q,r,h) in planned do
    t := clear (writeId t r (idAt t q) h) q
  return some (t,moved)

def sweepApply {n : Nat} (g : Geometry n) (s : State n) (a b : Fin n) (es : List (Event n)) :
    Option (State n × List (Fin n)) := Id.run do
  let mut t := s
  let mut moved : List (Fin n) := []
  let mut active : List (Event n) := []
  for group in eventGroups es do
    let some first := group.head? | continue
    let some (s',pushed) := groupPush g t group a | return none
    t := s'
    moved := moved ++ pushed
    active := (active.filter (fun ev => ev.rankEnd≥first.rank)) ++ group
    if active.any (fun ev =>
      match ev.cell with
      | none => false
      | some q => q != a && idAt t q != 0) then return none
  if idAt t b != 0 then return none
  return some (t,moved)

def axialEvents {n : Nat} (g : Geometry n) (a b : Fin n) (h : Facing) : List (Event n) :=
  let od := face (h.val+2)
  let port := (g.step a od).map Prod.snd
  [⟨some a,none,0,0⟩,⟨some b,port,1,1⟩]

/-- Complete default stable transition. Contact lists include blocked
unallocated cells; unknown geometry does not get treated as successful. -/
def transition {n : Nat} (g : Geometry n) (old : State n) (d : Facing) : Option (State n) := do
  if old.terminal != 0 then none else do
    let p := old.player
    let h := heading old p
    let port := face (h.val+d.val)
    let (q,td) ← g.step p port
    let stack := scan g old p
    let mut s := old
    if heart (idAt s q) then
      let moves ← pushPlan g s q td
      s := commitPush s moves
    if enemy (idAt s q) then s := combat g s q d
    else if idAt s q==0 then
      let nh := face (td.val+4-d.val)
      s := {writeId (clear s p) q 1 nh with player:=q}
      if d != 0 then
        let targets := ray g q nh
        let mut displaced : List (Fin n) := []
        for k in [:stack.length] do
          let some (a,ah,id) := stack[k]? | break
          let some (b,bh) := targets[k]? | break
          if displaced.contains a || idAt s a != id || heading s a != ah then break
          let events := if d==2 then axialEvents g a b ah else g.sweep p port h (k+1)
          let some (trial,pushed) := sweepApply g s a b events | break
          displaced := displaced++pushed
          s := clear (writeId trial b id bh) a
          if k+1<stack.length && (scan g s s.player).length<k+1 then break
    else none
    if let some theme := g.floor s.player then s := {s with theme:=theme}
    return finish g s

def edge {n : Nat} (g : Geometry n) (s t : State n) : Prop :=
  ∃ d : Facing, transition g s d=some t

def edgeBool {n : Nat} (g : Geometry n) (s t : State n) : Bool :=
  (List.finRange 4).any (fun d => transition g s d=some t)

theorem edgeBool_correct {n : Nat} (g : Geometry n) (s t : State n) :
    edgeBool g s t=true ↔ edge g s t := by
  have hall : ∀ d : Facing, d ∈ List.finRange 4 := by decide
  simp [edgeBool,edge,List.any_eq_true,hall]

theorem successful_path_bound {n : Nat} (g : Geometry n) {s t : State n}
    {xs : List (State n)} (p : HyperbolicBugma.Path (edge g) s t xs) :
    ∃ ys, HyperbolicBugma.Path (edge g) s t ys ∧ ys.Nodup ∧ ys.length-1<42*n*97^n :=
  finite_run_bound p

end HyperbolicBugma.FullRules
