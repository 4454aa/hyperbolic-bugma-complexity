import FastSingleReference
import QuickQueryWire
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The union of the four single-window roots is closed under all
possible relaxed edges. A single checked reachability superset, rather
than four independently computed full distance tables, suffices for
the middle-window-only certificate. -/
def singleUnionOrdinary (T : ThinNetwork) (u : Nat) : Bool :=
  if u==wn T then false
  else if u==sp T then true
  else if T.cut[u/4]!.isSome then
    match T.ports.toList.findIdx? (fun x=>x==u) with
    | none=>false
    | some j=>[10,14].contains (j/2)
  else (quickQueryPoints T.atlas u).all (fun x=>decide (middleZone x))

def singleUnionAudit (T : ThinNetwork) : Bool :=
  let seen:=singleSeen T
  computeClosureOK seen (sp T) (singleNext T) &&
  (List.range seen.size).all (fun u=>!seen[u]! || singleUnionOrdinary T u) &&
  ([20,21,28,29]:List Nat).all (fun r=>(quickQueryPoints T.atlas T.ports[r]!).all (fun x=>decide (middleZone x)))

def singleUnionChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>singleUnionAudit T

theorem single_union_edge_subset {T : ThinNetwork} {root u v : Nat}
    (hr : root∈([20,21,28,29]:List Nat)) (h : v∈nextThin T root u) :
    v∈singleNext T u := by
  unfold nextThin at h
  unfold singleNext
  by_cases hu:u=sp T
  · simp only [hu,beq_self_eq_true,if_true] at h ⊢
    apply List.mem_flatMap.mpr
    exact ⟨root,hr,by rw [quick_root_eq];exact h⟩
  · simp only [hu,beq_iff_eq,if_false] at h ⊢
    by_cases hc : (decide (u≥sp T) || T.cut[u/4]!.isSome)=true
    · simp [hc] at h
    · simp only [hc,if_false,Bool.false_eq_true,quick_base_eq] at h ⊢
      exact (List.mem_filter.mp h).1

theorem single_union_walk_subset {T : ThinNetwork} {root u v k : Nat}
    (hr : root∈([20,21,28,29]:List Nat))
    (h : FastDistances.Walk (nextThin T root) u v k) :
    FastDistances.Walk (singleNext T) u v k := by
  induction h with
  | nil u=>exact FastDistances.Walk.nil u
  | cons he _ ih=>exact FastDistances.Walk.cons (single_union_edge_subset hr he) ih

theorem single_union_root_query {T : ThinNetwork} {root : Nat}
    (h : singleUnionAudit T=true) (hr : root∈([20,21,28,29]:List Nat)) :
    (queries T.atlas T.ports[root]!).all (fun x=>decide (middleZone x))=true := by
  unfold singleUnionAudit at h
  simp only [Bool.and_eq_true] at h
  have H:=List.all_eq_true.mp h.2 root hr
  rwa [quickQueryPoints_eq] at H

theorem single_union_reached {T : ThinNetwork} {root u k : Nat}
    (h : singleUnionAudit T=true) (hr : root∈([20,21,28,29]:List Nat))
    (w : FastDistances.Walk (nextThin T root) (sp T) u k) :
    singleUnionOrdinary T u=true := by
  unfold singleUnionAudit at h
  simp only [Bool.and_eq_true] at h
  have hroot : (singleSeen T)[sp T]! =true := by
    have H:=h.1.1
    unfold computeClosureOK at H
    exact (Bool.and_eq_true_iff.mp H).1
  have hseen:=outer_walk_seen h.1.1 hroot (single_union_walk_subset hr w)
  have H:=List.all_eq_true.mp h.1.2 u (List.mem_range.mpr (outer_seen_bound hseen))
  simpa [hseen] using H

theorem single_union_sound (hu : singleUnionChecked=true)
    (hr : periodicReferenceChecked=true) :
    singleReferenceChecked=true := by
  unfold singleUnionChecked at hu
  cases hB:buildThin (periodicAtlas 4) with
  | none=>simp [hB] at hu
  | some N=>
    have hP:periodicReference=some (thick N):=by
      unfold periodicReference
      rw [buildNetwork_thin,hB]
      rfl
    have hc : checkReference (thick N)=true:=by simpa [periodicReferenceChecked,hP] using hr
    have hU : singleUnionAudit N=true:=by simpa [hB] using hu
    unfold singleReferenceChecked
    rw [hP]
    apply List.all_eq_true.mpr
    intro r hrr
    have hrl : r<64:=by
      simp at hrr
      rcases hrr with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨gi,hgi,hck,hsz,_⟩:=root_window_group (root_window_test hc hrl).1
    apply List.all_eq_true.mpr
    intro u hu
    by_cases hp:present (table (thick N) r) u=true
    · by_cases hsp:u=special (thick N)
      · subst u
        have H:=single_union_root_query hU hrr
        have hw : special (thick N) ≠ win (thick N) := by unfold win;omega
        simpa [rootSingleAt,hp,hw] using H
      · obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
        have W:=parent_witness hck ha
        rw [←nextThin_eq] at W
        have H:=single_union_reached hU hrr W
        change singleUnionOrdinary N u=true at H
        unfold singleUnionOrdinary at H
        change u≠sp N at hsp
        simp only [hsp,beq_iff_eq,if_false,quickQueryPoints_eq] at H
        simpa [rootSingleAt,hp,show u≠special (thick N) from hsp,show sp N=special (thick N) from rfl,show wn N=win (thick N) from rfl] using H
    · have hp' : present (table (thick N) r) u=false:=by cases hC:present (table (thick N) r) u <;> simp_all
      simp [rootSingleAt,hp']
end HyperbolicBugma.GlobalTransport
