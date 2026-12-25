import RootChart
import RootSingleReady
import GroupChartData
import TransportSound
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem result_port_iff {T : Network} {root j c : Nat} {ls : Table} :
    (⟨root,some j,c⟩ : Trip)∈result T root ls ↔
      j<T.ports.size ∧ ∃ a,lookup ls T.ports[j]! = some a ∧ a.cost=c := by
  unfold result
  rw [List.mem_append,List.mem_filterMap]
  constructor
  · intro h
    rcases h with ⟨i,hi,he⟩|h
    · cases hm : lookup ls T.ports[i]! with
      | none=>simp [hm] at he
      | some a=>
        simp only [hm,Option.map_some,Option.some.injEq,Trip.mk.injEq,Option.some.injEq,true_and] at he
        rcases he with ⟨hij,hc⟩
        subst_vars
        exact ⟨List.mem_range.mp hi,a,hm,rfl⟩
    · cases hw : lookup ls (win T) <;> simp [hw,Option.map,Option.toList] at h
  · rintro ⟨hj,a,ha,hc⟩
    exact Or.inl ⟨j,List.mem_range.mpr hj,by simp [ha,hc]⟩

theorem result_win_iff {T : Network} {root c : Nat} {ls : Table} :
    (⟨root,none,c⟩ : Trip)∈result T root ls ↔
      ∃ a,lookup ls (win T)=some a ∧ a.cost=c := by
  unfold result
  rw [List.mem_append,List.mem_filterMap]
  constructor
  · intro h
    rcases h with ⟨i,hi,he⟩|h
    · cases hm : lookup ls T.ports[i]! <;> simp [hm,Option.map] at he
    · cases hw : lookup ls (win T) with
      | none=>simp [hw] at h
      | some a=>
        simp [hw,Option.map,Option.toList] at h
        exact ⟨a,rfl,h.symm⟩
  · rintro ⟨a,ha,hc⟩
    exact Or.inr (by simp [ha,hc,Option.map,Option.toList])

theorem checked_reference_ready {kind : WindowKind} {T : Network}
    (hT : periodicReference=some T) (hcheck : checkReference T=true)
    {root gi : Nat} (hr : root<64) (hgi : ownerGroup root=some gi)
    (hg : groupAllowed kind groups[gi]!) (hq : ∀ x,windowQuery groups[gi]! x=true→kind.query x) :
    check (table T root) (special T) (next T root)=true ∧
    ∀ u,present (table T root) u=true→RootChartReady kind T root u := by
  have hroot:=(root_window_test hcheck hr).1
  obtain ⟨i,hi,hc,hs,hw⟩:=root_window_group hroot
  have he : i=gi := by rw [hgi] at hi; exact (Option.some.inj hi).symm
  subst i
  refine ⟨hc,?_⟩
  intro u hu
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hu
  exact readiness_of_checks hT hg hq hs hu (hw _ (lookup_bound ha))

theorem single_reference_ready {j : Nat} {T : Network}
    (hT : periodicReference=some T) (hcheck : checkReference T=true)
    (hsingle : singleReferenceChecked=true)
    {root : Nat} (hr : root∈([20,21,28,29]:List Nat)) :
    check (table T root) (special T) (next T root)=true ∧
    ∀ u,present (table T root) u=true→RootChartReady (.single j) T root u := by
  have hrt : root<64 := by simp at hr; omega
  have hroot:=(root_window_test hcheck hrt).1
  obtain ⟨i,hi,hc,hs,hw⟩:=root_window_group hroot
  refine ⟨hc,?_⟩
  intro u hu
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hu
  exact readiness_single hT hs hu (single_reference_test hT hsingle hr (lookup_bound ha))

/-- The checked reference table is a genuine exact shortest distance in any
periodic copy of the room. Statements include both forward witnesses and a
lower bound against all paths on the new actual atlas. -/
theorem periodic_port_distance {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hn : 3≤n) (hg : kind.good n)
    {l k r l' k' r' c : Nat}
    (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    (hl' : l'<4) (hk' : k'<8) (hr' : r'<2) (ha' : kind.allowedLayer l')
    (hc : check (table T (2*(8*l+k)+r)) (special T) (next T (2*(8*l+k)+r))=true)
    (hready : ∀ u,present (table T (2*(8*l+k)+r)) u=true→RootChartReady kind T (2*(8*l+k)+r) u)
    (htrip : (⟨2*(8*l+k)+r,some (2*(8*l'+k')+r'),c⟩ : Trip)∈result T (2*(8*l+k)+r) (table T (2*(8*l+k)+r))) :
    FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (special U)
      U.ports[2*(8*(kind.layerImage n l')+k')+r']! c ∧
    ∀ d,FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (special U)
      U.ports[2*(8*(kind.layerImage n l')+k')+r']! d → c≤d := by
  obtain ⟨_,a,hlk,hc'⟩:=result_port_iff.mp htrip
  have hw:=exact_distance hc hlk
  have hv:=normal_root_query hT hl' hk' hr' ha'
  rw [networkMap_port hT hU hn hg hl' hk' hr' ha']
  have hwalk:=periodic_walk_chart hT hU hn hg hl hk hr ha hc hready (Or.inr (Or.inr hv))
  refine ⟨(hwalk c).mpr (by simpa only [hc'] using hw.1),?_⟩
  intro d hd
  simpa only [hc'] using hw.2 d ((hwalk d).mp hd)

end HyperbolicBugma.GlobalTransport
