import ComponentDegree
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.BandwidthDP HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

def orderOK {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (xs : List (Fin N)) : Bool :=
  decide xs.Nodup && (List.finRange N).all (fun u=>xs.contains u) &&
    (List.finRange N).all (fun u=>(List.finRange N).all (fun v=>!adj u v || decide (xs.idxOf u≤xs.idxOf v+w)))

theorem orderOK_spec {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (xs : List (Fin N)) :
    orderOK adj w xs=true ↔ xs.Nodup ∧ (∀ v,v∈xs) ∧
      (∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) := by
  simp only [orderOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨hn,hall⟩,hspan⟩
    refine ⟨hn,fun v=>List.contains_iff_mem.mp (hall v (finRange_mem v)),?_⟩
    intro u v h
    have H:=hspan u (finRange_mem u) v (finRange_mem v)
    simpa [h] using H
  · rintro ⟨hn,hall,hspan⟩
    refine ⟨⟨hn,fun v _=>List.contains_iff_mem.mpr (hall v)⟩,?_⟩
    intro u _ v _
    cases h:adj u v with
    | false=>simp [h]
    | true=>simp [h,hspan u v h]

def chooseComponentOrder {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (r : Fin N) :
    Option (List (Fin (component adj r).length)) :=
  ((layers (componentAdj adj r) (neighbors (componentAdj adj r)) w (component adj r).length).find?
    (fun e=>orderOK (componentAdj adj r) w e.reverseOrder)).map (fun e=>e.reverseOrder)

theorem find_present {A : Type} (p : A→Bool) (xs : List A)
    (h : ∃ x∈xs,p x=true) : ∃ y,xs.find? p=some y ∧ p y=true := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih=>
    cases he:p a with
    | true=>exact ⟨a,by simp [he],he⟩
    | false=>
      obtain ⟨x,hx,hp⟩:=h
      have hx':x∈xs:= (List.mem_cons.mp hx).resolve_left (fun e=>by subst x;simp [he] at hp)
      obtain ⟨y,hy,hy'⟩:=ih ⟨x,hx',hp⟩
      exact ⟨y,by simpa [he] using hy,hy'⟩

theorem choose_component_correct {N w : Nat} (hw : 0<w) {adj : Fin N→Fin N→Bool}
    (sym : ∀ {u v},adj u v=true→adj v u=true) (irr : ∀ u,adj u u=false)
    {xs : List (Fin N)} (hn : xs.Nodup) (hall : ∀ v,v∈xs)
    (hspan : ∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) (r : Fin N) :
    ∃ ys,chooseComponentOrder adj w r=some ys ∧ ys.Nodup ∧ (∀ v,v∈ys) ∧
      (∀ u v,componentAdj adj r u v=true→ys.idxOf u≤ys.idxOf v+w) := by
  obtain ⟨e,he,ha⟩:=component_order_recover (adj:=adj) hw sym irr hn hall hspan r
  obtain ⟨y,hy,hy'⟩:=find_present (fun e=>orderOK (componentAdj adj r) w e.reverseOrder) _
    ⟨e,he,(orderOK_spec _ _ _).mpr ha⟩
  exact ⟨y.reverseOrder,by unfold chooseComponentOrder;rw [hy];rfl,(orderOK_spec _ _ _).mp hy'⟩
end HyperbolicBugma.ComponentFlood
