import EarlyRegionGroup
import PointDirectionAudit
import SingleUnionAudit
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def qualZone (gi:Nat) (x:Vec) : Bool :=
  if gi==6 then decide (middleZone x) else windowQuery groups[gi]! x

def qualFastZone (gi:Nat) (x:Vec) : Bool :=
  if gi==6 then decide (fastMiddle x) else fastWindowRegion gi x

theorem qual_fast_zone_eq (gi:Nat) (x:Vec) : qualFastZone gi x=qualZone gi x := by
  simp [qualFastZone,qualZone,fast_middle_eq,fast_window_region_eq]

def qualTerminal (T:ThinNetwork) (gi u:Nat) : Bool :=
  if u==sp T then true
  else if u==wn T then gi==4
  else if u≥sp T then false
  else if T.cut[u/4]!.isSome then
    match T.ports.toList.findIdx? (fun x=>x==u) with
    | none=>false
    | some j=>groups[gi]!.contains (j/2)
  else true

def qualOrdinary (T:ThinNetwork) (gi u:Nat) : Bool :=
  qualTerminal T gi u &&
    (if u≥sp T || T.cut[u/4]!.isSome then true
     else (quickQueryPoints T.atlas u).all (qualFastZone gi) &&
       (quickExtendedQueries T.atlas u [0,1,2,3]).all (fastWordAllowed gi) &&
       [0,1,2,3].all (pointsDirectionClass T.atlas (parkIndex parkedCells) u))

def qualRoot (T:ThinNetwork) (gi root:Nat) : Bool :=
  (quickQueryPoints T.atlas T.ports[root]!).all (qualFastZone gi) &&
  (quickExtendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0]).all (fastWordAllowed gi) &&
  [if root%2=0 then 2 else 0].all (pointsDirectionClass T.atlas (parkIndex parkedCells) T.ports[root]!)

def qualGroup (T:ThinNetwork) (gi:Nat) : Bool :=
  let nx:=earlyGroupNext T gi
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=> !seen[u]! || qualOrdinary T gi u) &&
  (groupRoots T gi).all (qualRoot T gi)

def qualBatch (gs:List Nat) : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>gs.all (qualGroup T)

theorem qual_reached {T:ThinNetwork} {gi root u k:Nat}
    (h : qualGroup T gi=true) (hr : root∈groupRoots T gi)
    (w : FastDistances.Walk (nextThin T root) (sp T) u k) : qualOrdinary T gi u=true := by
  unfold qualGroup at h
  simp only [early_group_next_eq,Bool.and_eq_true] at h
  have hs:(groupSeen T gi)[sp T]! =true := by
    have H:=h.1.1
    unfold computeClosureOK at H
    exact (Bool.and_eq_true_iff.mp H).1
  have H:=outer_walk_seen h.1.1 hs (group_walk_subset hr w)
  have hh:=List.all_eq_true.mp h.1.2 u (List.mem_range.mpr (outer_seen_bound H))
  simpa [H] using hh

theorem qual_first {T:ThinNetwork} {gi root:Nat}
    (h:qualGroup T gi=true) (hr:root∈groupRoots T gi) : qualRoot T gi root=true := by
  unfold qualGroup at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 root hr
end HyperbolicBugma.GlobalTransport
