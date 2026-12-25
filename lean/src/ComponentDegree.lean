import ComponentWitnessOrder
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.BandwidthDP HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

theorem nodup_subset_len {A : Type} [BEq A] [LawfulBEq A] {xs ys : List A}
    (hn : xs.Nodup) (h : ∀ a∈xs,a∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih=>
    have H:=List.nodup_cons.mp hn
    have ha:a∈ys:=h a (by simp)
    have hs : ∀ v∈xs,v∈ys.erase a := by
      intro v hv
      have hne : v≠a := fun he=>H.1 (he ▸ hv)
      exact (List.mem_erase_of_ne hne).mpr (h v (by simp [hv]))
    have hh:=ih H.2 hs
    rw [List.length_erase_of_mem ha] at hh
    have hp : 0<ys.length := by
      cases ys with
      | nil=>simp at ha
      | cons _ _=>simp
    simp
    omega

theorem idxOf_inj_on {A : Type} [BEq A] [LawfulBEq A] {xs : List A} {a b : A}
    (ha : a∈xs) (hb : b∈xs) (h : xs.idxOf a=xs.idxOf b) : a=b := by
  have ha':=getOpt_idxOf ha
  have hb':=getOpt_idxOf hb
  rw [h,hb'] at ha'
  exact (Option.some.inj ha').symm

def neighbors {N : Nat} (adj : Fin N→Fin N→Bool) (v : Fin N) := (List.finRange N).filter (adj v)

theorem neighbors_mem {N : Nat} {adj : Fin N→Fin N→Bool} {u v : Fin N} :
    v∈neighbors adj u ↔ adj u v=true := by simp [neighbors,finRange_mem]

theorem degree_le_width {N w : Nat} {adj : Fin N→Fin N→Bool}
    (sym : ∀ {u v},adj u v=true→adj v u=true) (irr : ∀ u,adj u u=false)
    {xs : List (Fin N)} (hall : ∀ v,v∈xs)
    (hspan : ∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) (u : Fin N) : (neighbors adj u).length≤2*w := by
  let r:=xs.idxOf u
  let rs:=(neighbors adj u).map xs.idxOf
  have hnd : rs.Nodup := List.Pairwise.map _
    (fun _ _ hn he=>hn (idxOf_inj_on (hall _) (hall _) he))
    (List.Sublist.nodup List.filter_sublist (finRange_nodup N))
  let interval:=(List.range' (r-w) (2*w+1)).erase r
  have hrmem:r∈List.range' (r-w) (2*w+1):=List.mem_range'_1.mpr (by omega)
  have hsub : ∀ a∈rs,a∈interval := by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    have h:=neighbors_mem.mp hv
    have h1:=hspan u v h
    have h2:=hspan v u (sym h)
    have he : xs.idxOf v≠r := by
      intro hE
      have e:v=u:=idxOf_inj_on (hall v) (hall u) hE
      subst v
      simp [irr] at h
    exact (List.mem_erase_of_ne he).mpr (List.mem_range'_1.mpr (by dsimp [r] at *;omega))
  have H:=nodup_subset_len hnd hsub
  have hlen : interval.length=2*w:=by simp [interval,List.length_erase_of_mem hrmem]
  simp [rs,hlen] at H
  exact H

theorem component_order_recover {N w : Nat} (hw : 0<w) {adj : Fin N→Fin N→Bool}
    (sym : ∀ {u v},adj u v=true→adj v u=true) (irr : ∀ u,adj u u=false)
    {xs : List (Fin N)} (hn : xs.Nodup) (hall : ∀ v,v∈xs)
    (hspan : ∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) (r : Fin N) :
    ∃ e∈layers (componentAdj adj r) (neighbors (componentAdj adj r)) w (component adj r).length,
      e.reverseOrder.Nodup ∧ (∀ v,v∈e.reverseOrder) ∧
      (∀ u v,componentAdj adj r u v=true→e.reverseOrder.idxOf u≤e.reverseOrder.idxOf v+w) := by
  let c:=component adj r
  let zs:=restrictedOrder c xs
  have hnd:zs.Nodup:=restriction_nodup hn
  have hfull:∀ v,v∈zs:=restriction_full (component_nodup adj r) hall
  have hsp : ∀ u v,componentAdj adj r u v=true→zs.idxOf u≤zs.idxOf v+w := restriction_span hall hspan
  have sym' : ∀ {u v},componentAdj adj r u v=true→componentAdj adj r v u=true := by
    intro u v h;exact sym h
  have irr' : ∀ u,componentAdj adj r u u=false := fun u=>irr c[u.val]
  have hlen:zs.length=c.length:=by
    have h1:=nodup_subset_len hnd (fun v _=>finRange_mem v)
    have h2:=nodup_subset_len (finRange_nodup c.length) (fun v _=>hfull v)
    simp at h1 h2
    omega
  obtain ⟨e,he,hresult⟩:=recover_order hw sym' (fun u v h=>neighbors_mem.mpr h)
    (component_connected sym r) (degree_le_width sym' irr' hfull hsp) hnd hfull hsp
  exact ⟨e,by simpa [hlen] using he,hresult⟩
end HyperbolicBugma.ComponentFlood
