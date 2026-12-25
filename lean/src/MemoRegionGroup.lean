import FastMaskedGroup
import MemoLookup
import FastRegion
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.MemoLookup
set_option maxHeartbeats 1500000
def fastWindowRegion (gi:Nat) (x:Vec) : Bool :=
  let group:=groups[gi]!
  if group.foldl min 32 / 8=0 then decide (nonpos (forward seam0.v x) ∨ fastMiddle x)
  else if group.foldl max 0 / 8=3 then decide (fastMiddleAfter x ∨ fastLastAfter x)
  else decide (fastMiddle x ∨ fastMiddleAfter x)
theorem fast_window_region_eq (gi:Nat) (x:Vec) : fastWindowRegion gi x=windowQuery groups[gi]! x := by
  unfold fastWindowRegion windowQuery
  simp only [fast_middle_eq,fast_middle_after_eq,fast_last_after_eq,firstQuery,middleQuery,lastQuery]

abbrev RegionWindowMemo := Std.HashMap Vec Bool

def memoRegionPoints (gi : Nat) : List Vec→RegionWindowMemo→Bool×RegionWindowMemo
  | [],m=>(true,m)
  | x::xs,m=>
    let (ok,m'):=MemoLookup.get (fastWindowRegion gi) m x
    if ok then memoRegionPoints gi xs m' else (false,m')
theorem memo_region_points_spec {m : RegionWindowMemo} {gi : Nat} (hm : Valid (fastWindowRegion gi) m) (xs:List Vec) :
    (memoRegionPoints gi xs m).1=xs.all (fastWindowRegion gi) ∧ Valid (fastWindowRegion gi) (memoRegionPoints gi xs m).2 := by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,hm⟩
  | cons x xs ih=>
    have H:=MemoLookup.get_spec hm x
    cases he:MemoLookup.get (fastWindowRegion gi) m x with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      cases ok with
      | false =>simp only [memoRegionPoints,he,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,List.all_cons,←H.1,Bool.false_and];exact ⟨True.intro,H.2⟩
      | true =>simpa only [memoRegionPoints,he,Prod.fst,Prod.snd,if_true,List.all_cons,←H.1,Bool.true_and] using ih H.2

def memoRegionAt (T:ThinNetwork) (gi u:Nat) (m:RegionWindowMemo) : Bool×RegionWindowMemo :=
  if zoneThin T groups[gi]! (u/4) then memoRegionPoints gi (quickQueryPoints T.atlas u) m else (false,m)
theorem memo_region_at_spec {m:RegionWindowMemo} {gi:Nat} (hm:Valid (fastWindowRegion gi) m) (T:ThinNetwork) (u:Nat) :
    (memoRegionAt T gi u m).1=quickGroupWindow T gi u ∧ Valid (fastWindowRegion gi) (memoRegionAt T gi u m).2 := by
  unfold memoRegionAt quickGroupWindow
  cases h:zoneThin T groups[gi]! (u/4)
  · simp only [h,Bool.false_eq_true,if_false,Prod.fst,Prod.snd,Bool.false_and];exact ⟨True.intro,hm⟩
  · simp only [h,if_true,Bool.true_and]
    have H:=memo_region_points_spec hm (quickQueryPoints T.atlas u)
    refine ⟨?_,H.2⟩
    rw [H.1]
    exact congrArg (List.all (quickQueryPoints T.atlas u)) (funext (fast_window_region_eq gi))

def memoRegionList (T:ThinNetwork) (gi:Nat) (seen:Array Bool) : List Nat→RegionWindowMemo→List (Option Bool)×RegionWindowMemo
  | [],m=>([],m)
  | u::us,m=>
    if seen[u]! || T.ports.contains u then
      let (ok,m'):=memoRegionAt T gi u m
      let (ls,m''):=memoRegionList T gi seen us m'
      (some ok::ls,m'')
    else
      let (ls,m'):=memoRegionList T gi seen us m
      (none::ls,m')
theorem memo_region_list_spec {m:RegionWindowMemo} {gi:Nat} (hm:Valid (fastWindowRegion gi) m) (T:ThinNetwork) (seen:Array Bool) (us:List Nat) :
    (memoRegionList T gi seen us m).1=us.map (fun u=>if seen[u]! || T.ports.contains u then some (quickGroupWindow T gi u) else none) ∧ Valid (fastWindowRegion gi) (memoRegionList T gi seen us m).2 := by
  induction us generalizing m with
  | nil=>exact ⟨rfl,hm⟩
  | cons u us ih=>
    by_cases H:(seen[u]! || T.ports.contains u)=true
    · simp only [memoRegionList,H,if_true,List.map_cons]
      have h:=memo_region_at_spec hm T u
      cases he:memoRegionAt T gi u m with
      | mk ok m'=>
        simp only [he,Prod.fst,Prod.snd] at h ⊢
        have h':=ih h.2
        cases hl:memoRegionList T gi seen us m' with
        | mk ls m''=>simp only [hl,Prod.fst,Prod.snd] at h' ⊢;exact ⟨by rw [h.1,h'.1],h'.2⟩
    · simp only [memoRegionList,H,if_false,List.map_cons,Bool.false_eq_true]
      have h:=ih hm
      cases hl:memoRegionList T gi seen us m with
      | mk ls m'=>simp only [hl,Prod.fst,Prod.snd] at h ⊢;exact ⟨by rw [h.1],h.2⟩

def memoRegionCache (T:ThinNetwork) (C:ThinCache) (gi:Nat) : ThinWindowCache :=
  let seen:=sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi)
  (memoRegionList T gi seen (List.range (sp T)) ∅).1.toArray
theorem memo_region_cache_eq (T:ThinNetwork) (C:ThinCache) (gi:Nat) : memoRegionCache T C gi=quickWindowCache T C gi := by
  unfold memoRegionCache quickWindowCache
  dsimp only
  rw [(memo_region_list_spec (MemoLookup.empty_valid (fastWindowRegion gi)) T _ _).1]
  rw [←List.toArray_range, List.map_toArray]
end HyperbolicBugma.GlobalTransport
