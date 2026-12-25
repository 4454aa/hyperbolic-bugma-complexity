import EdgeScratchSharp
import FullRules

/-! Resource invariant for the actual heart-chain follow loop, whose
displacement list accumulates across individual atomic sweeps. -/
namespace HyperbolicBugma.FollowScratch
open HyperbolicBugma.FullState HyperbolicBugma.FullRules
open HyperbolicBugma.SweepScratchBound HyperbolicBugma.EdgeScratchSharp
open HyperbolicBugma.FullGeometry HyperbolicBugma.Physical

def eventCap (n : Nat) := max 144 (20*(4*n+1))
def pushCap (n : Nat) := eventCap n*(n+1)

def SweepBounded {n : Nat} (g : Geometry n) : Prop :=
  ∀ p d h k, (g.sweep p d h k).length≤eventCap n

theorem exact_bounded {n : Nat} (fs : Vector Frame n) (floor : Fin n→Option (Fin 7)) :
    SweepBounded (build fs floor) := fun p d h k => exactSweep_bound_sharp fs p d h k

structure FollowAcc (n : Nat) where
  state : State n
  displaced : List (Fin n)

def chooseEvents {n : Nat} (g : Geometry n) (a b : Fin n) (ah : Facing)
    (p : Fin n) (port h d : Facing) (k : Nat) : List (Event n) :=
  if d==2 then axialEvents g a b ah else g.sweep p port h (k+1)

theorem chooseEvents_bound {n : Nat} (g : Geometry n) (hg : SweepBounded g)
    (a b : Fin n) (ah : Facing) (p : Fin n) (port h d : Facing) (k : Nat) :
    (chooseEvents g a b ah p port h d k).length≤eventCap n := by
  unfold chooseEvents
  split
  · simp only [axialEvents,List.length_cons,List.length_nil,eventCap]
    exact Nat.le_trans (show 2≤144 by decide) (Nat.le_max_left ..)
  · exact hg _ _ _ _

def followEntry {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing)
    (k : Nat) (r : FollowAcc n) : ForInStep (FollowAcc n) := Id.run do
  let s := r.state
  let displaced := r.displaced
  let some (a,ah,id) := stack[k]? | return .done r
  let some (b,bh) := targets[k]? | return .done r
  if displaced.contains a || idAt s a != id || heading s a != ah then return .done r
  let events := chooseEvents g a b ah p port h d k
  let some (trial,pushed) := sweepApply g s a b events | return .done r
  let s := clear (writeId trial b id bh) a
  let next : FollowAcc n := ⟨s,displaced++pushed⟩
  if k+1<stack.length && (scan g s s.player).length<k+1 then return .done next
  return .yield next

def summary {n : Nat} : ForInStep (FollowAcc n)→FollowAcc n
  | .done a => a
  | .yield a => a

theorem entry_bound {n : Nat} (g : Geometry n) (hg : SweepBounded g)
    (stack : List (HeartEntry n)) (targets : List (Fin n×Facing)) (p : Fin n)
    (port h d : Facing) (k : Nat) (r : FollowAcc n) :
    (summary (followEntry g stack targets p port h d k r)).displaced.length ≤
    r.displaced.length+pushCap n := by
  unfold followEntry
  simp only [Id.run,bind,Pure.pure]
  cases H : stack[k]? with
  | none => simp [H,summary]
  | some x =>
    rcases x with ⟨a,ah,id⟩
    simp only [H]
    cases H' : targets[k]? with
    | none => simp [H',summary]
    | some y =>
      rcases y with ⟨b,bh⟩
      simp only [H']
      split
      · simp [summary]
      · cases hm : sweepApply g r.state a b (chooseEvents g a b ah p port h d k) with
        | none => simp [hm,summary]
        | some z =>
          rcases z with ⟨t,pushed⟩
          simp only [hm]
          have H0 := sweepApply_moved_bound g r.state a b _ hm
          have H1 := chooseEvents_bound g hg a b ah p port h d k
          have H2 := Nat.le_trans H0 (Nat.mul_le_mul_right (n+1) H1)
          split <;> simp only [summary,List.length_append] <;> unfold pushCap <;> omega

def followLoop {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing) :
    List Nat → FollowAcc n→FollowAcc n
  | [],r => r
  | k::ks,r =>
    match followEntry g stack targets p port h d k r with
    | .done t => t
    | .yield t => followLoop g stack targets p port h d ks t

theorem loop_bound {n : Nat} (g : Geometry n) (hg : SweepBounded g)
    (stack : List (HeartEntry n)) (targets : List (Fin n×Facing)) (p : Fin n)
    (port h d : Facing) (ks : List Nat) (r : FollowAcc n) :
    (followLoop g stack targets p port h d ks r).displaced.length≤
    r.displaced.length+ks.length*pushCap n := by
  induction ks generalizing r with
  | nil => simp [followLoop]
  | cons k ks ih =>
    have H := entry_bound g hg stack targets p port h d k r
    unfold followLoop
    cases he : followEntry g stack targets p port h d k r with
    | done t =>
      simp only [he,summary] at H
      simp only [List.length_cons,Nat.add_mul]
      omega
    | yield t =>
      simp only [he,summary] at H
      have H' := ih t
      simp only [List.length_cons,Nat.add_mul]
      omega

def followChain {n : Nat} (g : Geometry n) (stack : List (HeartEntry n))
    (targets : List (Fin n×Facing)) (p : Fin n) (port h d : Facing)
    (s : State n) : FollowAcc n :=
  followLoop g stack targets p port h d (List.range stack.length) ⟨s,[]⟩

theorem chain_displaced_bound {n : Nat} (g : Geometry n) (hg : SweepBounded g)
    (stack : List (HeartEntry n)) (targets : List (Fin n×Facing)) (p : Fin n)
    (port h d : Facing) (s : State n) (hs : stack.length≤n) :
    (followChain g stack targets p port h d s).displaced.length ≤ n*pushCap n := by
  have H := loop_bound g hg stack targets p port h d (List.range stack.length) ⟨s,[]⟩
  unfold followChain
  simp at H
  exact Nat.le_trans H (Nat.mul_le_mul_right _ hs)

end HyperbolicBugma.FollowScratch
