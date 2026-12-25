import OuterCaseComputeCore
import OuterGeometryCompute
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic HyperbolicBugma.FastDistances
open HyperbolicBugma.GlobalTransport.Thin

/-- Reuse the exact computation-only closed union. The semantic
classifier is definitionally identical to its Boolean implementation. -/
def auditDirections (T : ThinNetwork) : Bool := computeAuditDirections T
def periodicDirectionsChecked : Bool := computePeriodicDirectionsChecked

theorem outer_seen_bound {seen : Array Bool} {u : Nat} (h : seen[u]! =true) : u<seen.size := by
  by_cases hb:u<seen.size
  · exact hb
  · have he : seen[u]?=none := Array.getElem?_eq_none (by omega)
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,he] at h
    contradiction

theorem outer_seen_closed {seen : Array Bool} {root : Nat} {next : Nat→List Nat}
    (hc : computeClosureOK seen root next=true) {u v : Nat}
    (hu : seen[u]! =true) (hv : v∈next u) : seen[v]! =true := by
  unfold computeClosureOK at hc
  simp only [Bool.and_eq_true] at hc
  have H:=List.all_eq_true.mp hc.2 u (List.mem_range.mpr (outer_seen_bound hu))
  simp only [hu,Bool.not_true,Bool.false_or] at H
  exact List.all_eq_true.mp H v hv

theorem outer_walk_seen {seen : Array Bool} {root : Nat} {next : Nat→List Nat}
    (hc : computeClosureOK seen root next=true) {u v k : Nat}
    (hu : seen[u]! =true) (w : Walk next u v k) : seen[v]! =true := by
  induction w with
  | nil=>exact hu
  | cons he _ ih=>exact ih (outer_seen_closed hc hu he)

theorem outer_root_seen {T : ThinNetwork}
    (hc : computeClosureOK (sparseReachBool (sp T+2) (sp T) (quickNextUnion T))
      (sp T) (quickNextUnion T)=true)
    {root u k : Nat} (hr : root<T.ports.size) (w : Walk (nextThin T root) (sp T) u k) :
    (sparseReachBool (sp T+2) (sp T) (quickNextUnion T))[u]! =true := by
  have w' := root_walk_subset hr w
  rw [←show quickNextUnion T=nextUnion T from funext (quick_union_eq T)] at w'
  have hroot : (sparseReachBool (sp T+2) (sp T) (quickNextUnion T))[sp T]! =true := by
    unfold computeClosureOK at hc
    exact (Bool.and_eq_true_iff.mp hc).1
  exact outer_walk_seen hc hroot w'

theorem direction_audit_reached {T : ThinNetwork} (h : auditDirections T=true)
    {root u k : Nat} (hr : root<T.ports.size) (hw : Walk (nextThin T root) (sp T) u k)
    (hu : u<sp T) (hc : T.cut[u/4]!.isSome=false) :
    directionClassAt T.atlas parkedCells u [0,1,2,3]=true := by
  unfold auditDirections computeAuditDirections at h
  simp only [Bool.and_eq_true] at h
  have hs:=outer_root_seen h.1.1 hr hw
  have hh:=List.all_eq_true.mp h.1.2 u (List.mem_range.mpr (outer_seen_bound hs))
  simp only [hs,Bool.not_true,hc,Bool.false_or,Bool.or_false,show ¬u≥sp T by omega,decide_false] at hh
  exact hh

theorem direction_audit_first {T : ThinNetwork} (h : auditDirections T=true)
    {root : Nat} (hr : root<T.ports.size) :
    directionClassAt T.atlas parkedCells T.ports[root]! [if root%2=0 then 2 else 0]=true := by
  unfold auditDirections computeAuditDirections at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 root (List.mem_range.mpr hr)

theorem ref_directions_reached {T : Network} (hT : periodicReference=some T)
    (h : periodicDirectionsChecked=true) {root u k : Nat} (hr : root<T.ports.size)
    (w : Walk (next T root) (special T) u k) (hu : u<special T) (hc : T.cut[u/4]!.isSome=false) :
    directionClassAt T.atlas parkedCells u [0,1,2,3]=true := by
  unfold periodicDirectionsChecked computePeriodicDirectionsChecked at h
  unfold periodicReference at hT
  rw [buildNetwork_thin] at hT
  cases he : buildThin (periodicAtlas 4) with
  | none=>rw [he] at hT;contradiction
  | some N=>
    rw [he] at hT h
    have heq : thick N=T:=Option.some.inj hT
    subst T
    rw [←nextThin_eq] at w
    exact direction_audit_reached h hr w hu hc

theorem ref_directions_first {T : Network} (hT : periodicReference=some T)
    (h : periodicDirectionsChecked=true) {root : Nat} (hr : root<T.ports.size) :
    directionClassAt T.atlas parkedCells T.ports[root]! [if root%2=0 then 2 else 0]=true := by
  unfold periodicDirectionsChecked computePeriodicDirectionsChecked at h
  unfold periodicReference at hT
  rw [buildNetwork_thin] at hT
  cases he : buildThin (periodicAtlas 4) with
  | none=>rw [he] at hT;contradiction
  | some N=>
    rw [he] at hT h
    have heq : thick N=T:=Option.some.inj hT
    subst T
    exact direction_audit_first h hr
end HyperbolicBugma.GlobalTransport
