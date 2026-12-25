import ComponentOrder
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.BandwidthDP HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

def listIndex {A : Type} [BEq A] [LawfulBEq A] (xs : List A) (x : A) (hx : x∈xs) : Fin xs.length :=
  ⟨xs.idxOf x,List.idxOf_lt_length hx⟩

theorem getOpt_idxOf {A : Type} [BEq A] [LawfulBEq A] {xs : List A} {a : A} (ha : a∈xs) :
    xs[xs.idxOf a]?=some a := by
  induction xs with
  | nil=>simp at ha
  | cons b xs ih=>
    by_cases he:b=a
    · subst b; simp
    · have h : (b==a)=false:=beq_eq_false_iff_ne.mpr he
      have ha' : a∈xs:=(List.mem_cons.mp ha).resolve_left (Ne.symm he)
      simpa [List.idxOf_cons,h] using ih ha'

theorem get_listIndex {A : Type} [BEq A] [LawfulBEq A] {xs : List A} {a : A} (ha : a∈xs) :
    xs[(listIndex xs a ha).val]=a := by
  have he:=getOpt_idxOf ha
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length ha)] at he
  exact Option.some.inj he

theorem listIndex_get {A : Type} [BEq A] [LawfulBEq A] {xs : List A} (hn : xs.Nodup) (i : Fin xs.length) :
    listIndex xs xs[i.val] (List.getElem_mem i.isLt)=i := by
  apply Fin.ext
  have h := getOpt_idxOf (List.getElem_mem (l:=xs) i.isLt)
  have h' : xs[i.val]?=some xs[i.val] := List.getElem?_eq_getElem i.isLt
  exact List.getElem?_inj (List.idxOf_lt_length (List.getElem_mem i.isLt)) hn (h.trans h'.symm)

def componentAdj {N : Nat} (adj : Fin N→Fin N→Bool) (r : Fin N)
    (i j : Fin (component adj r).length) : Bool := adj (component adj r)[i.val] (component adj r)[j.val]

theorem component_closed {N : Nat} {adj : Fin N→Fin N→Bool} {r : Fin N} : closed adj (component adj r) := by
  exact flood_budget adj N _ (by omega)

theorem component_map_reach {N : Nat} {adj : Fin N→Fin N→Bool} {r u v : Fin N}
    (hu : u∈component adj r) (h : Reach (fun u v=>adj u v=true) u v) :
    ∃ hv : v∈component adj r,Reach (fun i j=>componentAdj adj r i j=true)
      (listIndex (component adj r) u hu) (listIndex (component adj r) v hv) := by
  induction h with
  | refl=>exact ⟨hu,Reach.refl _⟩
  | @snoc b c _ he ih=>
    obtain ⟨hb,hr⟩:=ih
    have hc:=component_closed b hb c he
    refine ⟨hc,Reach.snoc hr ?_⟩
    unfold componentAdj
    simpa [get_listIndex] using he

theorem component_connected {N : Nat} {adj : Fin N→Fin N→Bool}
    (sym : ∀ {u v},adj u v=true→adj v u=true) (r : Fin N)
    (i j : Fin (component adj r).length) : Reach (fun a b=>componentAdj adj r a b=true) i j := by
  let u:=(component adj r)[i.val]
  let v:=(component adj r)[j.val]
  have hu:u∈component adj r:=List.getElem_mem i.isLt
  have hv:v∈component adj r:=List.getElem_mem j.isLt
  have h : Reach (fun a b=>adj a b=true) u v := reach_trans
    (reach_reverse sym ((component_exact adj r u).mp hu)) ((component_exact adj r v).mp hv)
  obtain ⟨hv',h'⟩:=component_map_reach hu h
  change Reach (fun a b=>componentAdj adj r a b=true)
    (listIndex (component adj r) (component adj r)[i.val] _) (listIndex (component adj r) (component adj r)[j.val] _) at h'
  rwa [listIndex_get (component_nodup adj r) i,listIndex_get (component_nodup adj r) j] at h'
end HyperbolicBugma.ComponentFlood
