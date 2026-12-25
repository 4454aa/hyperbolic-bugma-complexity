import ReadAudit
import Std
namespace HyperbolicBugma.FastAudit
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.ReadAudit

/-- Hashes are used only to speed up discovery and checking; the logical
    proof treats them as concrete exact equality checks, so collisions
    cannot invalidate a certificate. -/
instance : Hashable Entity := ⟨fun x=>mixHash (hash x.id) (hash x.h)⟩
instance : Hashable State := ⟨fun s=>mixHash (mixHash (hash s.player) (hash s.status))
    (s.cells.foldl (fun h x=>mixHash h (hash x)) (hash s.cells.size))⟩

/-- BFS only generates a candidate; closure is independently checked. -/
def generateFast (next : Vertex→Except String (List Vertex)) : Except String (Array Vertex) := do
  let mut seen : Std.HashSet Vertex := ({} : Std.HashSet Vertex).insert none
  let mut queue : Array Vertex := #[none]
  let mut processed:=0
  for i in [:1500] do
    if i≥queue.size then break
    let v:=queue[i]!
    let ns ← next v
    for u in ns do
      if !seen.contains u then
        seen:=seen.insert u
        queue:=queue.push u
    processed:=processed+1
  if processed !=queue.size then throw "queue exhausted"
  return queue

def vertexSet (xs : Array Vertex) : Std.HashSet Vertex :=
  Std.HashSet.ofList xs.toList

theorem vertexSet_contains (xs : Array Vertex) (v : Vertex) :
    (vertexSet xs).contains v=true ↔ v∈xs.toList := by
  rw [vertexSet,Std.HashSet.contains_ofList,List.contains_iff_mem]

def fastClosed (next : Vertex→Except String (List Vertex)) (xs : Array Vertex) : Bool :=
  let ix:=vertexSet xs
  ix.contains none &&
  xs.toList.all (fun v=>match next v with
    | .error _=>false
    | .ok us=>us.all (fun u=>ix.contains u))

theorem fast_root {next : Vertex→Except String (List Vertex)} {xs : Array Vertex}
    (hc : fastClosed next xs=true) : none∈xs.toList := by
  simp only [fastClosed,Bool.and_eq_true] at hc
  exact (vertexSet_contains xs none).mp hc.1

theorem fast_step {next : Vertex→Except String (List Vertex)} {xs : Array Vertex}
    {v w : Vertex} {us : List Vertex}
    (hc : fastClosed next xs=true) (hv : v∈xs.toList)
    (he : next v=.ok us) (hw : w∈us) : w∈xs.toList := by
  simp only [fastClosed,Bool.and_eq_true] at hc
  have hh:=List.all_eq_true.mp hc.2 v hv
  rw [he] at hh
  exact (vertexSet_contains xs w).mp (List.all_eq_true.mp hh w hw)

theorem fast_next {next : Vertex→Except String (List Vertex)} {xs : Array Vertex}
    {v : Vertex} (hc : fastClosed next xs=true) (hv : v∈xs.toList) :
    ∃ us,next v=.ok us := by
  simp only [fastClosed,Bool.and_eq_true] at hc
  have hh:=List.all_eq_true.mp hc.2 v hv
  cases he : next v with
  | error e=>simp [he] at hh
  | ok us=>exact ⟨us,rfl⟩

theorem fast_reachable {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {xs : Array Vertex} {v : Vertex} {n : Nat}
    (hc : fastClosed (CrossingTheorems.next g root rev cut) xs=true)
    (hr : Run g root rev cut v n) : v∈xs.toList := by
  induction hr with
  | nil=>exact fast_root hc
  | snoc run hcut hd hskip he hs ih=>
    obtain ⟨us,hu⟩:=fast_next hc ih
    have hmem:= (edge_iff hu _).mpr ⟨hcut,_,_,hd,rfl,hskip,he,hs⟩
    exact fast_step hc ih hu hmem

/-- Arbitrary executable per-vertex predicates over the actual first-return
    closure may be certified with the same independently verified hash set. -/
def auditFast (next : Vertex→Except String (List Vertex)) (ok : Vertex→Bool) : Bool :=
  match generateFast next with
  | .error _=>false
  | .ok xs=>fastClosed next xs && xs.toList.all ok

theorem auditedFast_run {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {ok : Vertex→Bool} {v : Vertex} {n : Nat}
    (hc : auditFast (CrossingTheorems.next g root rev cut) ok=true)
    (hr : Run g root rev cut v n) :
    ok v=true := by
  unfold auditFast at hc
  cases he : generateFast (CrossingTheorems.next g root rev cut) with
  | error e=>simp [he] at hc
  | ok xs=>
    simp only [he,Bool.and_eq_true] at hc
    exact List.all_eq_true.mp hc.2 v (fast_reachable hc.1 hr)

/-- Drop the unnecessary cost/parent bookkeeping in the old read audit.
    The checked closure still contains every actual run with no length bound. -/
def fastReads (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (CrossingTheorems.next g root rev cut)
    (fun v=>labelReads R g root rev cut ⟨v,0,none⟩)

theorem fastReads_action {R : Nat→Bool} {g : Geometry} {root : State} {rev : Bool}
    {cut : State→Bool} {v : Vertex} {n d : Nat}
    (ha : fastReads R g root rev cut=true)
    (hr : Run g root rev cut v n)
    (hn : v.any cut=false) (hd : d<4)
    (hs : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionReads R g (v.getD root) d=true := by
  have h:=auditedFast_run ha hr
  simp only [labelReads,hn,Bool.false_eq_true,if_false] at h
  exact by simpa [hs] using List.all_eq_true.mp h d (List.mem_range.mpr hd)

end HyperbolicBugma.FastAudit
