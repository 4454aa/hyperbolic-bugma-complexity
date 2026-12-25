import QualGroupCheck
import WorldFastRegionMemo
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.MemoLookup
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem qual_fast_zone_word (gi:Nat) : qualFastZone gi=fastWordAllowed gi := by
  funext x
  unfold qualFastZone fastWindowRegion fastWordAllowed
  rfl

abbrev QualMemo := Std.HashMap Vec Bool

def qualPointList (gi:Nat) : List Vec→QualMemo→Bool×QualMemo
  | [],m=>(true,m)
  | x::xs,m=>
    let (ok,m'):=MemoLookup.get (fastWordAllowed gi) m x
    if ok then qualPointList gi xs m' else (false,m')

theorem qual_point_list_spec {m:QualMemo} {gi:Nat} (hm:Valid (fastWordAllowed gi) m) (xs:List Vec) :
    (qualPointList gi xs m).1=xs.all (fastWordAllowed gi) ∧ Valid (fastWordAllowed gi) (qualPointList gi xs m).2 := by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,hm⟩
  | cons x xs ih=>
    have H:=MemoLookup.get_spec hm x
    cases he:MemoLookup.get (fastWordAllowed gi) m x with
    | mk ok m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      cases ok with
      | false=>simp only [qualPointList,he,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,List.all_cons,←H.1,Bool.false_and];exact ⟨True.intro,H.2⟩
      | true=>simpa only [qualPointList,he,Prod.fst,Prod.snd,if_true,List.all_cons,←H.1,Bool.true_and] using ih H.2

def qualMemoAt (T:ThinNetwork) (gi u:Nat) (m:QualMemo) : Bool×QualMemo :=
  if !qualTerminal T gi u then (false,m)
  else if u≥sp T || T.cut[u/4]!.isSome then (true,m)
  else
    let (ok,m'):=qualPointList gi (quickQueryPoints T.atlas u++quickExtendedQueries T.atlas u [0,1,2,3]) m
    (ok && [0,1,2,3].all (pointsDirectionClass T.atlas (parkIndex parkedCells) u),m')

theorem qual_memo_at_spec {m:QualMemo} {gi:Nat} (hm:Valid (fastWordAllowed gi) m) (T:ThinNetwork) (u:Nat) :
    (qualMemoAt T gi u m).1=qualOrdinary T gi u ∧ Valid (fastWordAllowed gi) (qualMemoAt T gi u m).2 := by
  unfold qualMemoAt qualOrdinary
  cases H:qualTerminal T gi u
  · simp [H,hm]
  · simp only [H,Bool.not_true,Bool.false_eq_true,if_false,Bool.true_and]
    cases he:(decide (u≥sp T) || T.cut[u/4]!.isSome)
    · simp only [he,Bool.false_eq_true,if_false]
      have H:=qual_point_list_spec hm (quickQueryPoints T.atlas u++quickExtendedQueries T.atlas u [0,1,2,3])
      exact ⟨by simp [H.1,List.all_append,qual_fast_zone_word],H.2⟩
    · simp [he,hm]

def qualMemoScan (T:ThinNetwork) (gi:Nat) (seen:Array Bool) : List Nat→QualMemo→Bool
  | [],_=>true
  | u::us,m=>
    if !seen[u]! then qualMemoScan T gi seen us m
    else
      let (ok,m'):=qualMemoAt T gi u m
      ok && qualMemoScan T gi seen us m'

theorem qual_memo_scan_eq {m:QualMemo} {gi:Nat} (hm:Valid (fastWordAllowed gi) m) (T:ThinNetwork) (seen:Array Bool) (us:List Nat) :
    qualMemoScan T gi seen us m=us.all (fun u=> !seen[u]! || qualOrdinary T gi u) := by
  induction us generalizing m with
  | nil=>rfl
  | cons u us ih=>
    cases H:seen[u]!
    · simp [qualMemoScan,H,ih hm]
    · simp only [qualMemoScan,H,Bool.not_true,Bool.false_eq_true,if_false,List.all_cons,Bool.false_or]
      have H:=qual_memo_at_spec hm T u
      rw [ih H.2,H.1]

def memoQualGroup (T:ThinNetwork) (gi:Nat) : Bool :=
  let nx:=earlyGroupNext T gi
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  computeClosureOK seen (sp T) nx &&
  qualMemoScan T gi seen (List.range seen.size) ∅ &&
  (groupRoots T gi).all (qualRoot T gi)

theorem memo_qual_group_eq (T:ThinNetwork) (gi:Nat) : memoQualGroup T gi=qualGroup T gi := by
  unfold memoQualGroup qualGroup
  dsimp only
  rw [qual_memo_scan_eq (MemoLookup.empty_valid _)]

def memoQualBatch (gs:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>gs.all (memoQualGroup T)

theorem memo_qual_batch_eq (gs:List Nat) : memoQualBatch gs=qualBatch gs := by
  unfold memoQualBatch qualBatch
  cases h:buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>dsimp only;rw [show memoQualGroup T=qualGroup T from funext (memo_qual_group_eq T)]
end HyperbolicBugma.GlobalTransport
