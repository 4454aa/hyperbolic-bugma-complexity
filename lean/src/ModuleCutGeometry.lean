import ModuleCutAudit
namespace HyperbolicBugma.ModuleCutGeometry
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19

theorem generic_cut_index {poses : List (Nat×Nat)} {p j : Nat}
    (h : poses.findIdx? (fun q=>q.1==p)=some j) :
    j<poses.length ∧ poses[j]!.1=p := by
  obtain ⟨hj,hm,_⟩:=List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hj,by simpa [getElem!_pos poses j hj] using hm⟩

theorem cut_member {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)}
    (H:cutAudit g R poses=true) {p j : Nat}
    (hj:poses.findIdx? (fun q=>q.1==p)=some j) :
    j<4 ∧ R p=true ∧ p<g.rows.size ∧ g.rows[p]!.links.length=4 ∧
      (∀ h<4,∀ a ah,step g p h=some (a,ah)→R a=true ∧ p≠a ∧ ah<4) := by
  obtain ⟨hj',hp⟩:=generic_cut_index hj
  unfold cutAudit at H
  simp only [Bool.and_eq_true,beq_iff_eq] at H
  have hm:=List.all_eq_true.mp H.2 poses[j]! (by rw [getElem!_pos poses j hj'];exact List.getElem_mem _)
  rcases he:poses[j]! with ⟨x,h0⟩
  simp only [he,hp,Prod.fst] at hm hp
  subst x
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hm
  refine ⟨by simpa [H.1] using hj',hm.1.1.1,hm.1.1.2,hm.1.2,?_⟩
  intro h hh a ah hs
  have hh':=List.all_eq_true.mp hm.2 h (List.mem_range.mpr hh)
  simpa [hs,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hh'

theorem step_heading_bound_at_cut {g : Geometry} {p h a ah : Nat}
    (hp:p<g.rows.size) (hlen:g.rows[p]!.links.length=4)
    (hs:step g p h=some (a,ah)) : h<4 := by
  by_cases hh:h<4
  · exact hh
  · have hbad:g.rows[p]!.links.length≤h:=by omega
    unfold step at hs
    rw [Array.getElem?_eq_getElem hp] at hs
    have hh' : g.rows[p].links.length≤h := by simpa [getElem!_pos g.rows p hp] using hbad
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none hh'] at hs
    change (none : Option Nat).bind _ = some (a,ah) at hs
    contradiction

theorem cut_carrier {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)}
    (H:cutAudit g R poses=true) {p j h a ah : Nat}
    (hj:poses.findIdx? (fun q=>q.1==p)=some j) (hs:step g p h=some (a,ah)) :
    j<4 ∧ R p=true ∧ R a=true ∧ p≠a ∧ h<4 ∧ ah<4 := by
  obtain ⟨hj4,hR,hp,hlen,ha⟩:=cut_member H hj
  have hh:=step_heading_bound_at_cut hp hlen hs
  obtain ⟨hRa,hpa,hah⟩:=ha h hh a ah hs
  exact ⟨hj4,hR,hRa,hpa,hh,hah⟩

theorem long_cut_carrier {s : State} {j a ah : Nat}
    (hc:cutIndexLong s=some j) (hs:step longGeometry s.player s.cells[s.player]!.h=some (a,ah)) :
    j<4 ∧ lockR19 s.player=true ∧ lockR19 a=true ∧
    s.player≠a ∧ s.cells[s.player]!.h<4 ∧ ah<4 :=
  cut_carrier long_cut_audit hc hs

theorem cross_cut_carrier {s : State} {j a ah : Nat}
    (hc:exitIndex s=some j) (hs:step crossingGeometry s.player s.cells[s.player]!.h=some (a,ah)) :
    j<4 ∧ crossR19 s.player=true ∧ crossR19 a=true ∧
    s.player≠a ∧ s.cells[s.player]!.h<4 ∧ ah<4 :=
  cut_carrier cross_cut_audit hc hs

end HyperbolicBugma.ModuleCutGeometry
