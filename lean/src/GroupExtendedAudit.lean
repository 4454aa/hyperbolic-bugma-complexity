import OuterGeometryAudit
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 1000000

/-- One sparse closure for each of the thirteen owner groups. No
individual shortest-path table or repeated full query evaluation is
required. Dropping the source-specific return filter can only enlarge
the reachable set, and cut poses remain terminal. -/
def groupRoots (T : ThinNetwork) (gi : Nat) : List Nat :=
  (List.range T.ports.size).filter (fun r=>ownerGroup r==some gi)
def groupNext (T : ThinNetwork) (gi u : Nat) : List Nat :=
  if u==sp T then (groupRoots T gi).flatMap (quickRootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (quickBaseAt T u).map Prod.snd
def groupSeen (T : ThinNetwork) (gi : Nat) : Array Bool :=
  sparseReachBool (sp T+2) (sp T) (groupNext T gi)

def groupQueryAudit (T : ThinNetwork) (gi : Nat) : Bool :=
  let seen:=groupSeen T gi
  computeClosureOK seen (sp T) (groupNext T gi) &&
  (List.range seen.size).all (fun u=> !seen[u]! || u≥sp T || T.cut[u/4]!.isSome ||
    (computeExtendedQueries T.atlas u [0,1,2,3]).all (wordAllowed gi)) &&
  (groupRoots T gi).all (fun r=>
    (computeExtendedQueries T.atlas T.ports[r]! [if r%2=0 then 2 else 0]).all (wordAllowed gi))

def groupExtendedChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>(List.range 13).all (groupQueryAudit T)

theorem group_root_mem {T : ThinNetwork} {gi root : Nat}
    (hr : root<T.ports.size) (hg : ownerGroup root=some gi) : root∈groupRoots T gi :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hr,by simp [hg]⟩
theorem group_edge_subset {T : ThinNetwork} {gi root u v : Nat}
    (hr : root∈groupRoots T gi) (h : v∈nextThin T root u) : v∈groupNext T gi u := by
  unfold nextThin at h
  unfold groupNext
  by_cases hu : u=sp T
  · simp only [hu,beq_self_eq_true,if_true] at h ⊢
    apply List.mem_flatMap.mpr
    exact ⟨root,hr,by rw [quick_root_eq];exact h⟩
  · simp only [hu,beq_iff_eq,if_false] at h ⊢
    by_cases hc : (decide (u≥sp T) || T.cut[u/4]!.isSome)=true
    · simp [hc] at h
    · simp only [hc,if_false,Bool.false_eq_true,quick_base_eq] at h ⊢
      exact (List.mem_filter.mp h).1
theorem group_walk_subset {T : ThinNetwork} {gi root u v k : Nat}
    (hr : root∈groupRoots T gi) (h : Walk (nextThin T root) u v k) : Walk (groupNext T gi) u v k := by
  induction h with
  | nil u=>exact Walk.nil u
  | cons he _ ih=>exact Walk.cons (group_edge_subset hr he) ih

theorem group_reached_queries {T : ThinNetwork} {gi root u k : Nat}
    (h : groupQueryAudit T gi=true) (hr : root∈groupRoots T gi)
    (w : Walk (nextThin T root) (sp T) u k) (hu : u<sp T) (hc : T.cut[u/4]!.isSome=false) :
    (computeExtendedQueries T.atlas u [0,1,2,3]).all (wordAllowed gi)=true := by
  unfold groupQueryAudit at h
  simp only [Bool.and_eq_true] at h
  have hroot : (groupSeen T gi)[sp T]! =true := by
    have H:=h.1.1
    unfold computeClosureOK at H
    exact (Bool.and_eq_true_iff.mp H).1
  have hseen:=outer_walk_seen h.1.1 hroot (group_walk_subset hr w)
  have H:=List.all_eq_true.mp h.1.2 u (List.mem_range.mpr (outer_seen_bound hseen))
  simpa only [hseen,Bool.not_true,Bool.false_or,Bool.or_false,show ¬u≥sp T by omega,decide_false,hc] using H

theorem group_first_queries {T : ThinNetwork} {gi root : Nat}
    (h : groupQueryAudit T gi=true) (hr : root∈groupRoots T gi) :
    (computeExtendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0]).all (wordAllowed gi)=true := by
  unfold groupQueryAudit at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 root hr
end HyperbolicBugma.GlobalTransport
