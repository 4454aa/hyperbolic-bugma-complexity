import ThinSparseBase
import GroupExtendedBridge
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 1500000
abbrev ThinWindowCache := Array (Option Bool)

def groupWindow (T : ThinNetwork) (gi u : Nat) : Bool :=
  zoneThin T groups[gi]! (u/4) && (queries T.atlas u).all (windowQuery groups[gi]!)

def thinWindowCache (T : ThinNetwork) (C : ThinCache) (gi : Nat) : ThinWindowCache :=
  let seen:=sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi)
  (Array.range (sp T)).map (fun u=>
    if seen[u]! || T.ports.contains u then some (groupWindow T gi u) else none)

def cachedGroupWindow (T : ThinNetwork) (W : ThinWindowCache) (gi u : Nat) : Bool :=
  match W[u]? with
  | some (some a)=>a
  | _=>groupWindow T gi u

theorem cachedGroupWindow_eq (T : ThinNetwork) (C : ThinCache) (gi u : Nat) :
    cachedGroupWindow T (thinWindowCache T C gi) gi u=groupWindow T gi u := by
  unfold cachedGroupWindow thinWindowCache
  dsimp only
  by_cases hu:u<sp T
  · have H : u<((Array.range (sp T)).map (fun u=>if (sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi))[u]! || T.ports.contains u then some (groupWindow T gi u) else none)).size := by simp [hu]
    rw [Array.getElem?_eq_getElem H,Array.getElem_map,Array.getElem_range]
    by_cases he : ((sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi))[u]! || T.ports.contains u)=true
    · simp only [he,if_pos]
    · simp only [he,Bool.false_eq_true,if_false]
  · have H : ((Array.range (sp T)).map (fun u=>if (sparseReachBool (sp T+2) (sp T) (cachedGroupNext T C gi))[u]! || T.ports.contains u then some (groupWindow T gi u) else none)).size≤u := by simp;omega
    rw [Array.getElem?_eq_none H]

def thinCachedWindowAt (T : ThinNetwork) (W : ThinWindowCache) (root gi : Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u==wn T then groups[gi]!.contains 5
  else
    let p:=if u==sp T then T.ports[root]!/4 else u/4
    let code:=if u==sp T then T.ports[root]! else u
    if u != sp T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>groups[gi]!.contains (j/2)
    else cachedGroupWindow T W gi code

theorem thinCachedWindowAt_eq (T : ThinNetwork) (C : ThinCache) (root gi : Nat) (ls : Table) (u : Nat) :
    thinCachedWindowAt T (thinWindowCache T C gi) root gi ls u=rootWindowThinAt T root groups[gi]! ls u := by
  unfold thinCachedWindowAt rootWindowThinAt
  simp only [cachedGroupWindow_eq,groupWindow]
  by_cases h : u==sp T <;> simp [h] <;> rfl

def thinSparseRoot (T : ThinNetwork) (C : ThinCache) (W : ThinWindowCache) (gi root : Nat) : Bool :=
  let ls:=thinCachedTable T C root
  check ls (sp T) (thinCachedNext T C root) && (ls.size==sp T+2) &&
    (List.range ls.size).all (thinCachedWindowAt T W root gi ls) &&
    sameTrip (resultThin T root ls) (expected.filter (fun t=>t.src==root))

theorem thinSparseRoot_eq {T : ThinNetwork} {gi root : Nat} (h : ownerGroup root=some gi) :
    thinSparseRoot T (thinBaseCache T) (thinWindowCache T (thinBaseCache T) gi) gi root =
      (rootWindowThinOK T root (tableThin T root) &&
       sameTrip (resultThin T root (tableThin T root)) (expected.filter (fun t=>t.src==root))) := by
  unfold thinSparseRoot rootWindowThinOK
  simp only [thinCachedTable_eq,thinCachedNext_eq,h]
  rw [show thinCachedWindowAt T (thinWindowCache T (thinBaseCache T) gi) root gi (tableThin T root)=
        rootWindowThinAt T root groups[gi]! (tableThin T root) from funext (thinCachedWindowAt_eq T _ root gi _)]

def rootsOfGroup (gi : Nat) : List Nat := (List.range 64).filter (fun r=>ownerGroup r==some gi)

def thinSparseGroup (T : ThinNetwork) (C : ThinCache) (gi : Nat) : Bool :=
  let W:=thinWindowCache T C gi
  (rootsOfGroup gi).all (thinSparseRoot T C W gi)

def thinSparseReferenceCheck : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>let C:=thinBaseCache T; (List.range 13).all (thinSparseGroup T C)

theorem root_owner_exists : (List.range 64).all (fun r=>(ownerGroup r).isSome)=true := by native_decide

theorem thinSparseReference_sound (h : thinSparseReferenceCheck=true) : periodicReferenceChecked=true := by
  rw [←periodicThinReference_eq]
  unfold thinSparseReferenceCheck periodicThinReferenceChecked at *
  cases he : buildThin (periodicAtlas 4) with
  | none=>simp [he] at h
  | some T=>
    simp only [he] at h ⊢
    unfold checkReferenceThin
    apply List.all_eq_true.mpr
    intro root hr
    obtain ⟨gi,hgi⟩:=Option.isSome_iff_exists.mp (List.all_eq_true.mp root_owner_exists root hr)
    have hbound:=owner_group_lt hgi
    have H:=List.all_eq_true.mp h gi (List.mem_range.mpr hbound)
    have hr' : root∈rootsOfGroup gi:=List.mem_filter.mpr ⟨hr,by simp [hgi]⟩
    have H':=List.all_eq_true.mp H root hr'
    rwa [thinSparseRoot_eq hgi] at H'
end HyperbolicBugma.GlobalTransport.Thin
