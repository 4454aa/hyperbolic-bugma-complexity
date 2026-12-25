import ComponentRelabel
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.BandwidthDP HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

def restrictedOrder {N : Nat} (c xs : List (Fin N)) : List (Fin c.length) :=
  (xs.filter (fun v=>c.contains v)).pmap (fun a h=>listIndex c a h)
    (fun _ h=>List.contains_iff_mem.mp (List.mem_filter.mp h).2)

theorem restriction_back {N : Nat} (c xs : List (Fin N)) :
    (restrictedOrder c xs).map (fun i=>c[i.val])=xs.filter (fun v=>c.contains v) := by
  unfold restrictedOrder
  rw [List.map_pmap]
  calc
    _ = (xs.filter (fun v=>c.contains v)).pmap (fun a (_ : a∈c)=>a)
        (fun _ h=>List.contains_iff_mem.mp (List.mem_filter.mp h).2) := by
      apply List.pmap_congr_left
      intro a _ h1 _
      exact get_listIndex h1
    _ = _ := by simp

theorem listGet_inj {A : Type} {c : List A} (hn : c.Nodup) {i j : Fin c.length}
    (h : c[i.val]=c[j.val]) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt hn
  simp [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt,h]

theorem idx_map_inj {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A→B) (inj : ∀ {a b},f a=f b→a=b) (xs : List A) (a : A) :
    (xs.map f).idxOf (f a)=xs.idxOf a := by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>
    by_cases h:b=a
    · subst b;simp
    · have hb : (b==a)=false:=beq_eq_false_iff_ne.mpr h
      have hc : (f b==f a)=false:=beq_eq_false_iff_ne.mpr (fun e=>h (inj e))
      simp [List.idxOf_cons,hb,hc,ih]

theorem restriction_nodup {N : Nat} {c xs : List (Fin N)} (hn : xs.Nodup) : (restrictedOrder c xs).Nodup := by
  have H : ((restrictedOrder c xs).map (fun i=>c[i.val])).Nodup := by
    rw [restriction_back]
    exact List.Sublist.nodup List.filter_sublist hn
  exact List.Pairwise.of_map _ (fun a b h e=>h (congrArg (fun i : Fin c.length=>c[i.val]) e)) H

theorem restriction_full {N : Nat} {c xs : List (Fin N)} (hc : c.Nodup) (hall : ∀ v,v∈xs)
    (i : Fin c.length) : i∈restrictedOrder c xs := by
  have hi : c[i.val]∈xs.filter (fun v=>c.contains v) := List.mem_filter.mpr
    ⟨hall _,List.contains_iff_mem.mpr (List.getElem_mem i.isLt)⟩
  rw [←restriction_back] at hi
  obtain ⟨j,hj,he⟩:=List.mem_map.mp hi
  have H:=listGet_inj hc he
  simpa [H] using hj

theorem restriction_span {N : Nat} {adj : Fin N→Fin N→Bool} {r : Fin N} {xs : List (Fin N)}
    (hall : ∀ v,v∈xs) (hspan : ∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w)
    (i j : Fin (component adj r).length) (he : componentAdj adj r i j=true) :
    (restrictedOrder (component adj r) xs).idxOf i ≤ (restrictedOrder (component adj r) xs).idxOf j+w := by
  let c:=component adj r
  have hc:c.Nodup:=component_nodup adj r
  have hi:c[i.val]∈xs.filter (fun v=>c.contains v):=List.mem_filter.mpr
    ⟨hall _,List.contains_iff_mem.mpr (List.getElem_mem i.isLt)⟩
  have hj:c[j.val]∈xs.filter (fun v=>c.contains v):=List.mem_filter.mpr
    ⟨hall _,List.contains_iff_mem.mpr (List.getElem_mem j.isLt)⟩
  have H:=filtered_span _ hi hj (hspan c[i.val] c[j.val] he)
  rw [←restriction_back] at H
  rw [idx_map_inj (fun k : Fin c.length=>c[k.val]) (listGet_inj hc),idx_map_inj (fun k : Fin c.length=>c[k.val]) (listGet_inj hc)] at H
  exact H
end HyperbolicBugma.ComponentFlood
