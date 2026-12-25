import FastAudit
namespace HyperbolicBugma.FastAudit
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxHeartbeats 1000000

def generateLabels (next : Vertex→Except String (List Vertex)) : Except String (List Label) := do
  let mut seen : Std.HashSet Vertex := ({} : Std.HashSet Vertex).insert none
  let mut queue : Array Label := #[⟨none,0,none⟩]
  let mut processed:=0
  for i in [:1500] do
    if i≥queue.size then break
    let a:=queue[i]!
    let ns←next a.vertex
    for v in ns do
      if !seen.contains v then
        seen:=seen.insert v
        queue:=queue.push ⟨v,a.cost+1,a.vertex⟩
    processed:=processed+1
  if processed !=queue.size then throw "queue exhausted"
  return queue.toList

abbrev LabelIndex := Std.HashMap Vertex Label

def labelIndex : List Label→LabelIndex
  | []=>∅
  | a::ls=>(labelIndex ls).insert a.vertex a

theorem labelIndex_lookup (ls : List Label) (v : Vertex) : (labelIndex ls)[v]?=lookup ls v := by
  induction ls with
  | nil=>simp [labelIndex,lookup]
  | cons a ls ih=>
    unfold labelIndex
    rw [Std.HashMap.getElem?_insert]
    by_cases he:a.vertex=v
    · simp [he,lookup]
    · have hb : (a.vertex==v)=false:=beq_eq_false_iff_ne.mpr he
      simp [hb,lookup,he]
      exact ih

def indexedEdge (ix : LabelIndex) (a : Label) (v : Vertex) : Bool :=
  match ix[v]? with
  | some b=>decide (b.cost≤a.cost+1)
  | none=>false

def indexedClosed (next : Vertex→Except String (List Vertex)) (ls : List Label) : Bool :=
  let ix:=labelIndex ls
  ls.all (fun a=>match next a.vertex with
    | .ok vs=>vs.all (indexedEdge ix a)
    | .error _=>false)

def indexedParent (next : Vertex→Except String (List Vertex)) (ix : LabelIndex) (a : Label) : Bool :=
  if a.vertex.isNone then a.cost==0 else
  match ix[a.parent]?,next a.parent with
  | some p,.ok vs => (p.cost+1==a.cost) && vs.contains a.vertex
  | _,_=>false

def indexedParents (next : Vertex→Except String (List Vertex)) (ls : List Label) : Bool :=
  ls.all (indexedParent next (labelIndex ls))

theorem indexed_edge_eq (ls : List Label) (a : Label) (v : Vertex) :
    indexedEdge (labelIndex ls) a v=checkEdge ls a v := by
  simp [indexedEdge,checkEdge,labelIndex_lookup] <;> rfl

theorem indexed_closed_eq (next : Vertex→Except String (List Vertex)) (ls : List Label) :
    indexedClosed next ls=closed next ls := by
  unfold indexedClosed closed
  simp only [show ∀ a,indexedEdge (labelIndex ls) a=checkEdge ls a from fun a=>funext (indexed_edge_eq ls a)] <;> rfl

theorem indexed_parent_eq (next : Vertex→Except String (List Vertex)) (ls : List Label) (a : Label) :
    indexedParent next (labelIndex ls) a=checkParent next ls a := by
  simp [indexedParent,checkParent,labelIndex_lookup] <;> rfl

theorem indexed_parents_eq (next : Vertex→Except String (List Vertex)) (ls : List Label) :
    indexedParents next ls=parents next ls := by
  unfold indexedParents parents
  rw [show indexedParent next (labelIndex ls)=checkParent next ls from funext (indexed_parent_eq next ls)]
end HyperbolicBugma.FastAudit
