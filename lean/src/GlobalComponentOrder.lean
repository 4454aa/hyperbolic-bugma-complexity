import SourceGraph

namespace HyperbolicBugma.GlobalComponentOrder
open HyperbolicBugma.ComponentFlood HyperbolicBugma.BandwidthDP
open HyperbolicBugma.RouteContraction HyperbolicBugma.RankToOrder

/-- Deterministic canonical representative, independent of the flood
search insertion order. -/
def representative {N : Nat} (adj : Fin N→Fin N→Bool) (u : Fin N) : Fin N :=
  ((List.finRange N).find? (fun v=>(component adj u).contains v)).getD u

theorem representative_mem {N : Nat} (adj : Fin N→Fin N→Bool) (u : Fin N) :
    representative adj u∈component adj u := by
  have hm: u∈component adj u:=(component_exact adj u u).mpr (Reach.refl _)
  obtain ⟨r,hr,hR⟩:=find_present (fun v=>(component adj u).contains v) (List.finRange N)
    ⟨u,finRange_mem u,List.contains_iff_mem.mpr hm⟩
  unfold representative
  rw [hr]
  exact List.contains_iff_mem.mp hR

theorem component_mem_same {N : Nat} {adj : Fin N→Fin N→Bool}
    (sym:∀ {u v},adj u v=true→adj v u=true) {u v : Fin N}
    (h:Reach (fun a b=>adj a b=true) u v) (q : Fin N) :
    q∈component adj u ↔ q∈component adj v := by
  rw [component_exact,component_exact]
  exact ⟨fun hu=>reach_trans (reach_reverse sym h) hu,fun hv=>reach_trans h hv⟩

theorem rep_same {N : Nat} {adj : Fin N→Fin N→Bool}
    (sym:∀ {u v},adj u v=true→adj v u=true) {u v : Fin N}
    (h:Reach (fun a b=>adj a b=true) u v) :
    representative adj u=representative adj v := by
  have he : (fun q=>(component adj u).contains q)=(fun q=>(component adj v).contains q) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using component_mem_same sym h q
  obtain ⟨r,hr,hR⟩:=find_present (fun q=>(component adj u).contains q) (List.finRange N)
    ⟨u,finRange_mem u,List.contains_iff_mem.mpr ((component_exact adj u u).mpr (Reach.refl _))⟩
  have hr':(List.finRange N).find? (fun q=>(component adj v).contains q)=some r := by rwa [←he]
  unfold representative
  rw [hr,hr']
  rfl

theorem mem_rep_component {N : Nat} {adj : Fin N→Fin N→Bool}
    (sym:∀ {u v},adj u v=true→adj v u=true) (u : Fin N) :
    u∈component adj (representative adj u) :=
  (component_exact adj _ _).mpr (reach_reverse sym ((component_exact adj _ _).mp (representative_mem adj u)))

/-- Actual rank found by the previously certified component DP. The
failure branch is a deterministic fallback only; the final orderOK
check rejects such a failed order unless it is already valid. -/
def localRank {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (u : Fin N) : Nat :=
  let r:=representative adj u
  if hm:u∈component adj r then
    ((chooseComponentOrder adj w r).map (fun xs=>xs.idxOf (listIndex (component adj r) u hm))).getD u.val
  else u.val

theorem component_len_bound {N : Nat} (adj : Fin N→Fin N→Bool) (r : Fin N) :
    (component adj r).length≤N := by
  have H:=nodup_subset_len (component_nodup adj r) (fun u _=>finRange_mem u)
  simpa using H

/-- The only existential in this theorem is the proof witness supplied
from the cited bounded-width source, not a choice in the algorithm. -/
structure HasOrder {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) : Prop where
  existsOrder : ∃ xs : List (Fin N),xs.Nodup ∧ (∀ u,u∈xs) ∧
    (∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w)

theorem chosen_order {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) (r : Fin N) :
    ∃ xs,chooseComponentOrder adj w r=some xs ∧ xs.Nodup ∧ (∀ v,v∈xs) ∧
      (∀ u v,componentAdj adj r u v=true→xs.idxOf u≤xs.idxOf v+w) := by
  obtain ⟨xs,hn,hall,hspan⟩:=H.existsOrder
  exact choose_component_correct (adj:=adj) hw sym irr hn hall hspan r

theorem localRank_eval {N w : Nat} {adj : Fin N→Fin N→Bool} {u r : Fin N}
    (hrep:representative adj u=r) (hm:u∈component adj r)
    {xs : List (Fin (component adj r).length)}
    (hx:chooseComponentOrder adj w r=some xs) :
    localRank adj w u=xs.idxOf (listIndex (component adj r) u hm) := by
  unfold localRank
  rw [hrep]
  simp [hm,hx]

theorem localRank_bound {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) (u : Fin N) : localRank adj w u<N := by
  let r:=representative adj u
  have hm:=mem_rep_component (adj:=adj) sym u
  obtain ⟨xs,hx,hn,hall,_⟩:=chosen_order (adj:=adj) hw sym irr H r
  rw [localRank_eval (r:=r) rfl hm hx]
  have hb:xs.length≤(component adj r).length := by
    have H:=nodup_subset_len hn (fun u _=>finRange_mem u)
    simpa using H
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length (hall _)) (Nat.le_trans hb (component_len_bound adj r))

theorem localRank_inj_of_rep {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) {u v : Fin N}
    (hrep:representative adj u=representative adj v)
    (he:localRank adj w u=localRank adj w v) : u=v := by
  let r:=representative adj v
  have hu:u∈component adj r:=by
    change u∈component adj (representative adj v)
    rw [←hrep]
    exact mem_rep_component (adj:=adj) sym u
  have hv:v∈component adj r:=mem_rep_component (adj:=adj) sym v
  obtain ⟨xs,hx,_,hall,_⟩:=chosen_order (adj:=adj) hw sym irr H r
  rw [localRank_eval hrep hu hx,localRank_eval rfl hv hx] at he
  have hi:=idxOf_inj_on (hall _) (hall _) he
  exact (get_listIndex hu).symm.trans ((congrArg (fun j : Fin (component adj r).length=>(component adj r)[j.val]) hi).trans (get_listIndex hv))

theorem localRank_span {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) {u v : Fin N} (he:adj u v=true) :
    localRank adj w u≤localRank adj w v+w := by
  have hrep:=rep_same (adj:=adj) sym (Reach.snoc (Reach.refl _) he)
  let r:=representative adj v
  have hu:u∈component adj r:=by
    change u∈component adj (representative adj v)
    rw [←hrep]
    exact mem_rep_component (adj:=adj) sym u
  have hv:v∈component adj r:=mem_rep_component (adj:=adj) sym v
  obtain ⟨xs,hx,_,_,hspan⟩:=chosen_order (adj:=adj) hw sym irr H r
  rw [localRank_eval hrep hu hx,localRank_eval rfl hv hx]
  apply hspan
  unfold componentAdj
  rw [get_listIndex hu,get_listIndex hv]
  exact he

def globalKey {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (u : Fin N) : Nat :=
  N*(representative adj u).val+localRank adj w u

theorem globalKey_inj {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) {u v : Fin N}
    (h:globalKey adj w u=globalKey adj w v) : u=v := by
  have hU:=localRank_bound (adj:=adj) hw sym irr H u
  have hV:=localRank_bound (adj:=adj) hw sym irr H v
  have hN:0<N:=by omega
  have hu:globalKey adj w u % N=localRank adj w u := by
    simp [globalKey,Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hU]
  have hv:globalKey adj w v % N=localRank adj w v := by
    simp [globalKey,Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hV]
  have hL:localRank adj w u=localRank adj w v:=hu.symm.trans ((congrArg (fun q=>q%N) h).trans hv)
  have he:(representative adj u).val=(representative adj v).val := by
    unfold globalKey at h
    rw [hL] at h
    exact Nat.eq_of_mul_eq_mul_left hN (Nat.add_right_cancel h)
  exact localRank_inj_of_rep (adj:=adj) hw sym irr H (Fin.ext he) hL

theorem globalKey_span {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) {u v : Fin N}
    (he:adj u v=true) : globalKey adj w u≤globalKey adj w v+w := by
  have hrep:=rep_same (adj:=adj) sym (Reach.snoc (Reach.refl _) he)
  have h:=localRank_span (adj:=adj) hw sym irr H he
  unfold globalKey
  rw [hrep]
  omega

def recoverOrder {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) : Option (List (Fin N)) :=
  let xs:=rankOrder (globalKey adj w)
  if orderOK adj w xs then some xs else none

theorem recoverOrder_complete {N w : Nat} {adj : Fin N→Fin N→Bool}
    (hw:0<w) (sym:∀ {u v},adj u v=true→adj v u=true) (irr:∀ u,adj u u=false)
    (H:HasOrder adj w) : ∃ xs,recoverOrder adj w=some xs := by
  let xs:=rankOrder (globalKey adj w)
  have hOK:orderOK adj w xs=true:=(orderOK_spec _ _ _).mpr
    ⟨rankOrder_nodup _,rankOrder_full _,fun u v h=>
      rankOrder_span _ (globalKey_inj (adj:=adj) hw sym irr H) (globalKey_span (adj:=adj) hw sym irr H h)⟩
  refine ⟨xs,?_⟩
  change (if orderOK adj w xs then some xs else none)=some xs
  simp [hOK]

theorem recoverOrder_sound {N w : Nat} {adj : Fin N→Fin N→Bool} {xs : List (Fin N)}
    (h:recoverOrder adj w=some xs) :
    xs.Nodup ∧ (∀ v,v∈xs) ∧ (∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) := by
  unfold recoverOrder at h
  dsimp only at h
  split at h <;> rename_i he
  · have hh:=Option.some.inj h
    exact hh ▸ (orderOK_spec _ _ _).mp he
  · contradiction

end HyperbolicBugma.GlobalComponentOrder
