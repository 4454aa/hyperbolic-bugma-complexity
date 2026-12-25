import FastWorldBatches
import MemoLookup
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.MemoLookup
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

abbrev WorldMemo := Std.HashMap (Nat×Vec) Bool
def worldPointEval (k : Nat×Vec) : Bool := fastWorldPointSafe k.1 k.2

def memoPointAll (gi : Nat) : List Vec→WorldMemo→Bool×WorldMemo
  | [],m=>(true,m)
  | x::xs,m=>
    let (ok,m'):=MemoLookup.get worldPointEval m (gi,x)
    if ok then memoPointAll gi xs m' else (false,m')

theorem memo_point_all_spec {m : WorldMemo} (hm : Valid worldPointEval m)
    (gi : Nat) (xs : List Vec) :
    (memoPointAll gi xs m).1=xs.all (fastWorldPointSafe gi) ∧
    Valid worldPointEval (memoPointAll gi xs m).2 := by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,hm⟩
  | cons x xs ih=>
    have H:=MemoLookup.get_spec hm (gi,x)
    cases he:MemoLookup.get worldPointEval m (gi,x) with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd,worldPointEval] at H
      cases h:ok
      · simp [memoPointAll,he,H.1.symm,H.2,h]
      · simpa [memoPointAll,he,H.1.symm,h] using ih H.2

def memoWorldAction (idx : Index) (gi : Nat) (F : Frame) (d : Nat) (m : WorldMemo) : Bool×WorldMemo :=
  if d<4 then
    let xs:=directWorldPoints F d
    let (ok,m'):=memoPointAll gi xs m
    (ok && (xs.take 4).all (fun x=>(idx.get? x).isSome) &&
      ((xs.drop 5).all (fun x=>(idx.get? x).isSome && (x==xs[1]! || x != xs[2]!))),m')
  else (false,m)

theorem memo_action_spec {m : WorldMemo} (hm : Valid worldPointEval m)
    (idx : Index) (gi : Nat) (F : Frame) (d : Nat) :
    (memoWorldAction idx gi F d m).1=directWorldAction idx gi F d ∧
    Valid worldPointEval (memoWorldAction idx gi F d m).2 := by
  unfold memoWorldAction directWorldAction
  by_cases h:d<4
  · simp only [h,if_true]
    have H:=memo_point_all_spec hm gi (directWorldPoints F d)
    cases he:memoPointAll gi (directWorldPoints F d) m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [he,H.1,H.2]
  · simp [h,hm]

def memoWorldRun (idx : Index) (gi : Nat) (F : Frame) : List Nat→WorldMemo→Option Frame×WorldMemo
  | [],m=>(some F,m)
  | d::ds,m=>
    let (ok,m'):=memoWorldAction idx gi F d m
    if ok then memoWorldRun idx gi (nextFrame F d) ds m' else (none,m')

theorem memo_run_spec {m : WorldMemo} (hm : Valid worldPointEval m)
    (idx : Index) (gi : Nat) (F : Frame) (ds : List Nat) :
    (memoWorldRun idx gi F ds m).1=directWorldRun idx gi F ds ∧
    Valid worldPointEval (memoWorldRun idx gi F ds m).2 := by
  induction ds generalizing F m with
  | nil=>exact ⟨rfl,hm⟩
  | cons d ds ih=>
    have H:=memo_action_spec hm idx gi F d
    cases he:memoWorldAction idx gi F d m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      cases h:ok
      · simp [memoWorldRun,directWorldRun,he,h,H.1.symm,H.2]
      · simpa [memoWorldRun,directWorldRun,he,h,H.1.symm] using ih H.2 (nextFrame F d)

def memoWorldWord (idx : Index) (c : SafeWireWord) (m : WorldMemo) : Bool×WorldMemo :=
  match ownerGroup c.src with
  | none=>(false,m)
  | some gi=>
    if c.src/2<32 ∧ c.dst/2<32 then
      let (v,m'):=memoWorldRun idx gi (wireRefFrame (c.src/2)) c.dirs m
      (v == some (wireRefFrame (c.dst/2)),m')
    else (false,m)

theorem memo_word_spec {m : WorldMemo} (hm : Valid worldPointEval m) (idx : Index) (c : SafeWireWord) :
    (memoWorldWord idx c m).1=directWorldOne idx c ∧
    Valid worldPointEval (memoWorldWord idx c m).2 := by
  unfold memoWorldWord directWorldOne
  cases he:ownerGroup c.src with
  | none=>exact ⟨rfl,hm⟩
  | some gi=>
    by_cases h:c.src/2<32∧c.dst/2<32
    · simp only [h,if_true,decide_true,Bool.true_and]
      have H:=memo_run_spec hm idx gi (wireRefFrame (c.src/2)) c.dirs
      cases ht:memoWorldRun idx gi (wireRefFrame (c.src/2)) c.dirs m with
      | mk v m'=>
        rw [ht] at H
        simp only [Prod.fst,Prod.snd] at H
        simp [ht,H.1,H.2]
    · simp [h,hm]

def memoWorldWords (idx : Index) : List SafeWireWord→WorldMemo→Bool
  | [],_=>true
  | c::cs,m=>
    let (ok,m'):=memoWorldWord idx c m
    ok && memoWorldWords idx cs m'

theorem memo_words_eq {m : WorldMemo} (hm : Valid worldPointEval m) (idx : Index) (cs : List SafeWireWord) :
    memoWorldWords idx cs m=cs.all (directWorldOne idx) := by
  induction cs generalizing m with
  | nil=>rfl
  | cons c cs ih=>
    have H:=memo_word_spec hm idx c
    cases he:memoWorldWord idx c m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [memoWorldWords,he,H.1,ih H.2]

def memoWorldBatch (i : Nat) : Bool :=
  memoWorldWords worldWireMap ((safeWireWords.drop (7*i)).take 7) ∅

theorem memoWorldBatch_eq (i : Nat) : memoWorldBatch i=directWorldBatch i := by
  unfold memoWorldBatch directWorldBatch
  exact memo_words_eq (empty_valid _) _ _
end HyperbolicBugma.GlobalTransport
