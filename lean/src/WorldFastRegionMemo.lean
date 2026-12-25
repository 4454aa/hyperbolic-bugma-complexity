import FastWorldBatches
import MemoLookup
import FastRegion
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.MemoLookup
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

abbrev RegionMemo := Std.HashMap (Nat×Vec) Bool
def fastRegionPointSafe (gi : Nat) (x : Vec) : Bool :=
  fastWordAllowed gi x && !(worldParkIndex.get? x).isSome &&
  x != goalCells[0]! && x != goalCells[1]!

theorem fast_region_point_safe_eq (gi : Nat) (x : Vec) : fastRegionPointSafe gi x=fastWorldPointSafe gi x := by
  unfold fastRegionPointSafe fastWorldPointSafe
  rw [fast_word_allowed_eq]

def regionPointEval (k : Nat×Vec) : Bool := fastRegionPointSafe k.1 k.2

def regionPointAll (gi : Nat) : List Vec→RegionMemo→Bool×RegionMemo
  | [],m=>(true,m)
  | x::xs,m=>
    let (ok,m'):=MemoLookup.get regionPointEval m (gi,x)
    if ok then regionPointAll gi xs m' else (false,m')

theorem region_point_all_spec {m : RegionMemo} (hm : Valid regionPointEval m)
    (gi : Nat) (xs : List Vec) :
    (regionPointAll gi xs m).1=xs.all (fastWorldPointSafe gi) ∧
    Valid regionPointEval (regionPointAll gi xs m).2 := by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,hm⟩
  | cons x xs ih=>
    have H:=MemoLookup.get_spec hm (gi,x)
    cases he:MemoLookup.get regionPointEval m (gi,x) with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd,regionPointEval,fast_region_point_safe_eq] at H
      cases h:ok
      · simp [regionPointAll,he,H.1.symm,H.2,h]
      · simpa [regionPointAll,he,H.1.symm,h] using ih H.2

def regionWorldAction (idx : Index) (gi : Nat) (F : Frame) (d : Nat) (m : RegionMemo) : Bool×RegionMemo :=
  if d<4 then
    let xs:=directWorldPoints F d
    let (ok,m'):=regionPointAll gi xs m
    (ok && (xs.take 4).all (fun x=>(idx.get? x).isSome) &&
      ((xs.drop 5).all (fun x=>(idx.get? x).isSome && (x==xs[1]! || x != xs[2]!))),m')
  else (false,m)

theorem region_action_spec {m : RegionMemo} (hm : Valid regionPointEval m)
    (idx : Index) (gi : Nat) (F : Frame) (d : Nat) :
    (regionWorldAction idx gi F d m).1=directWorldAction idx gi F d ∧
    Valid regionPointEval (regionWorldAction idx gi F d m).2 := by
  unfold regionWorldAction directWorldAction
  by_cases h:d<4
  · simp only [h,if_true]
    have H:=region_point_all_spec hm gi (directWorldPoints F d)
    cases he:regionPointAll gi (directWorldPoints F d) m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [he,H.1,H.2]
  · simp [h,hm]

def regionWorldRun (idx : Index) (gi : Nat) (F : Frame) : List Nat→RegionMemo→Option Frame×RegionMemo
  | [],m=>(some F,m)
  | d::ds,m=>
    let (ok,m'):=regionWorldAction idx gi F d m
    if ok then regionWorldRun idx gi (nextFrame F d) ds m' else (none,m')

theorem region_run_spec {m : RegionMemo} (hm : Valid regionPointEval m)
    (idx : Index) (gi : Nat) (F : Frame) (ds : List Nat) :
    (regionWorldRun idx gi F ds m).1=directWorldRun idx gi F ds ∧
    Valid regionPointEval (regionWorldRun idx gi F ds m).2 := by
  induction ds generalizing F m with
  | nil=>exact ⟨rfl,hm⟩
  | cons d ds ih=>
    have H:=region_action_spec hm idx gi F d
    cases he:regionWorldAction idx gi F d m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      cases h:ok
      · simp [regionWorldRun,directWorldRun,he,h,H.1.symm,H.2]
      · simpa [regionWorldRun,directWorldRun,he,h,H.1.symm] using ih H.2 (nextFrame F d)

def regionWorldWord (idx : Index) (c : SafeWireWord) (m : RegionMemo) : Bool×RegionMemo :=
  match ownerGroup c.src with
  | none=>(false,m)
  | some gi=>
    if c.src/2<32 ∧ c.dst/2<32 then
      let (v,m'):=regionWorldRun idx gi (wireRefFrame (c.src/2)) c.dirs m
      (v == some (wireRefFrame (c.dst/2)),m')
    else (false,m)

theorem region_word_spec {m : RegionMemo} (hm : Valid regionPointEval m) (idx : Index) (c : SafeWireWord) :
    (regionWorldWord idx c m).1=directWorldOne idx c ∧
    Valid regionPointEval (regionWorldWord idx c m).2 := by
  unfold regionWorldWord directWorldOne
  cases he:ownerGroup c.src with
  | none=>exact ⟨rfl,hm⟩
  | some gi=>
    by_cases h:c.src/2<32∧c.dst/2<32
    · simp only [h,if_true,decide_true,Bool.true_and]
      have H:=region_run_spec hm idx gi (wireRefFrame (c.src/2)) c.dirs
      cases ht:regionWorldRun idx gi (wireRefFrame (c.src/2)) c.dirs m with
      | mk v m'=>
        rw [ht] at H
        simp only [Prod.fst,Prod.snd] at H
        simp [ht,H.1,H.2]
    · simp [h,hm]

def regionWorldWords (idx : Index) : List SafeWireWord→RegionMemo→Bool
  | [],_=>true
  | c::cs,m=>
    let (ok,m'):=regionWorldWord idx c m
    ok && regionWorldWords idx cs m'

theorem region_words_eq {m : RegionMemo} (hm : Valid regionPointEval m) (idx : Index) (cs : List SafeWireWord) :
    regionWorldWords idx cs m=cs.all (directWorldOne idx) := by
  induction cs generalizing m with
  | nil=>rfl
  | cons c cs ih=>
    have H:=region_word_spec hm idx c
    cases he:regionWorldWord idx c m with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [regionWorldWords,he,H.1,ih H.2]

def regionWorldBatch (i : Nat) : Bool :=
  regionWorldWords worldWireMap ((safeWireWords.drop (7*i)).take 7) ∅

theorem regionWorldBatch_eq (i : Nat) : regionWorldBatch i=directWorldBatch i := by
  unfold regionWorldBatch directWorldBatch
  exact region_words_eq (empty_valid _) _ _
end HyperbolicBugma.GlobalTransport
