import NetworkBoardRep
namespace HyperbolicBugma.NetworkNodeRecords
open HyperbolicBugma.Game HyperbolicBugma.StripRoutes HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.ModuleCutMap

/-- Exact finite lookup of physical positions into logical strip nodes.
The independent of heading labeling is sufficient because each crossing
channel uses two separate physical cut cells. -/
abbrev LabelRecord := Nat×Node

def nodeAt (xs : List LabelRecord) (p _h:Nat) : Option Node :=
  (xs.find? (fun r=>r.1==p)).map Prod.snd

theorem nodeAt_some {xs : List LabelRecord} {p h : Nat} {z:Node}
    (H:nodeAt xs p h=some z) : (p,z)∈xs := by
  unfold nodeAt at H
  cases hh:xs.find? (fun r=>r.1==p) with
  | none=>simp [hh] at H
  | some r=>
    rcases r with ⟨q,v⟩
    have hm:=List.mem_of_find?_eq_some hh
    have he:=List.find?_some hh
    simp at he
    subst q
    simp [hh] at H
    subst v
    exact hm

theorem nodeAt_complete {xs : List LabelRecord} {p h : Nat} {z : Node}
    (Hunique:∀ a b,a∈xs→b∈xs→a.1=b.1→a.2=b.2)
    (H:(p,z)∈xs) : nodeAt xs p h=some z := by
  unfold nodeAt
  cases hh:xs.find? (fun r=>r.1==p) with
  | none=>
    have hn:=List.find?_eq_none.mp hh (p,z) H
    simp at hn
  | some r=>
    rcases r with ⟨q,v⟩
    have hm:=List.mem_of_find?_eq_some hh
    have he:=List.find?_some hh
    simp at he
    have hv:=Hunique _ _ hm H he
    simpa [hv]

theorem nodeAt_exists {xs : List LabelRecord} {p h : Nat} :
    (nodeAt xs p h).isSome=true↔∃ z,(p,z)∈xs := by
  constructor
  · intro H
    obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp H
    exact ⟨z,nodeAt_some hz⟩
  · rintro ⟨z,hz⟩
    unfold nodeAt
    cases hh:xs.find? (fun r=>r.1==p) with
    | none=>
      have hn:=List.find?_eq_none.mp hh (p,z) hz
      simp at hn
    | some r=>rfl

/-- The owner's geometric no-intersection condition only needs check
which list records are inside a chart. Matching the entire global cut
predicate to the chart's local cut follows from exact lookup, including
arbitrary source states rather than only the known witness paths. -/
theorem globalCut_of_records {xs:List LabelRecord} {R:Nat→Bool} {f:Nat→Nat}
    {poses:List (Nat×Nat)}
    (Hlabel:∀ q,R q=true→((∃ z,(f q,z)∈xs)↔
      ∃ j,(q,j)∈poses))
    (Hinj:∀ {p q},R p=true→R q=true→f p=f q→p=q)
    (Hposes:∀ p h,(p,h)∈poses→R p=true)
    (s:State) (q:Nat) (hq:R q=true) (hp:s.player=f q) :
    cut (nodeAt xs) s=chartCut poses f s := by
  apply Bool.eq_iff_iff.mpr
  unfold cut chartCut
  rw [nodeAt_exists,locCut_iff,hp,Hlabel q hq]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,List.mem_map.mpr ⟨(q,j),hj,rfl⟩⟩
  · rintro ⟨h,hm⟩
    obtain ⟨p,hp',he⟩:=List.mem_map.mp hm
    rcases p with ⟨p,j⟩
    have he':p=q:=Hinj (Hposes p j hp') hq (congrArg Prod.fst he)
    subst p
    exact ⟨j,hp'⟩

end HyperbolicBugma.NetworkNodeRecords
