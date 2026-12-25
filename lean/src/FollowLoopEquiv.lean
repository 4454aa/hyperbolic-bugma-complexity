import FollowScratch

namespace HyperbolicBugma.FollowEquiv
open HyperbolicBugma.FullState HyperbolicBugma.FullRules HyperbolicBugma.FollowScratch

abbrev RawAcc (n : Nat) := MProd (List (Fin n)) (State n)

def toRaw {n : Nat} (r : FollowAcc n) : RawAcc n := ⟨r.displaced,r.state⟩

def mapStep {n : Nat} : ForInStep (FollowAcc n) → ForInStep (RawAcc n)
  | .done r => .done (toRaw r)
  | .yield r => .yield (toRaw r)

def rawEntry {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing)
    (k : Nat) (r : RawAcc n) : Option (ForInStep (RawAcc n)) := do
  let displaced := r.fst
  let s := r.snd
  let some (a,ah,id) := stack[k]? | return .done ⟨displaced,s⟩
  let some (b,bh) := targets[k]? | return .done ⟨displaced,s⟩
  if displaced.contains a || idAt s a != id || heading s a != ah then return .done ⟨displaced,s⟩
  let events := if d==2 then axialEvents g a b ah else g.sweep p port h (k+1)
  let some (trial,pushed) := sweepApply g s a b events | return .done ⟨displaced,s⟩
  let displaced := displaced++pushed
  let s := clear (writeId trial b id bh) a
  if k+1<stack.length && (scan g s s.player).length<k+1 then return .done ⟨displaced,s⟩
  return .yield ⟨displaced,s⟩

theorem rawEntry_eq {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing)
    (k : Nat) (r : FollowAcc n) :
    rawEntry g stack targets p port h d k (toRaw r)=some (mapStep (followEntry g stack targets p port h d k r)) := by
  unfold rawEntry followEntry
  simp only [Id.run,bind,Pure.pure,toRaw,chooseEvents]
  cases hs : stack[k]? with
  | none => simp [hs,mapStep,toRaw]
  | some x =>
    rcases x with ⟨a,ah,id⟩
    simp only [hs]
    cases ht : targets[k]? with
    | none => simp [ht,mapStep,toRaw]
    | some y =>
      rcases y with ⟨b,bh⟩
      simp only [ht]
      split
      · simp [mapStep,toRaw]
      · cases hm : sweepApply g r.state a b (if d==2 then axialEvents g a b ah else g.sweep p port h (k+1)) with
        | none => simp [hm,mapStep,toRaw]
        | some z =>
          rcases z with ⟨t,ps⟩
          simp only [hm]
          split <;> simp [mapStep,toRaw]

theorem rawLoop_eq {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing)
    (ks : List Nat) (r : FollowAcc n) :
    forIn (m:=Option) ks (toRaw r) (rawEntry g stack targets p port h d)=
      some (toRaw (followLoop g stack targets p port h d ks r)) := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    rw [List.forIn_cons,rawEntry_eq,followLoop]
    cases he : followEntry g stack targets p port h d k r with
    | done t => rfl
    | yield t => exact ih t

theorem rawRange_eq {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing) (s : State n) :
    forIn (m:=Option) [:stack.length] (⟨[],s⟩ : RawAcc n) (rawEntry g stack targets p port h d)=
      some (toRaw (followChain g stack targets p port h d s)) := by
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range']
  exact rawLoop_eq g stack targets p port h d (List.range stack.length) ⟨s,[]⟩

def oldFollow {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing) (s : State n) : Option (State n) := do
  let mut s := s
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
  return s

theorem oldFollow_eq {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing) (s : State n) :
    oldFollow g stack targets p port h d s=some (followChain g stack targets p port h d s).state := by
  unfold oldFollow
  change (forIn (m:=Option) [:stack.length] (⟨[],s⟩ : RawAcc n) (rawEntry g stack targets p port h d)).bind (fun r=>some r.snd)=_
  rw [rawRange_eq]
  rfl


end HyperbolicBugma.FollowEquiv
