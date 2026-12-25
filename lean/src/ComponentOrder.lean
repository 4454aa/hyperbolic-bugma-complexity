import ComponentFlood
namespace HyperbolicBugma.ComponentFlood
open HyperbolicBugma.BandwidthDP HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

theorem finRange_nodup (N : Nat) : (List.finRange N).Nodup := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨v,_,he⟩:=List.mem_map.mp h
      have H:=congrArg Fin.val he
      simp at H
    · apply List.Pairwise.map _ (fun a b hab he=>hab (Fin.succ_inj.mp he)) ih

theorem marked_nodup {N : Nat} (p : Fin N→Bool) : (marked p).Nodup :=
  List.Sublist.nodup List.filter_sublist (finRange_nodup N)

theorem flood_nodup {N : Nat} (adj : Fin N→Fin N→Bool) (k : Nat) {s : List (Fin N)} (h : s.Nodup) :
    (flood adj k s).Nodup := by
  induction k generalizing s with
  | zero=>exact h
  | succ k ih=>exact ih (marked_nodup _)

theorem component_nodup {N : Nat} (adj : Fin N→Fin N→Bool) (r : Fin N) : (component adj r).Nodup :=
  flood_nodup adj N (marked_nodup _)

/-- Filtering an ordering never increases the index distance between
retained vertices. In particular, induced components keep the same
bandwidth bound, even if their vertices are interleaved. -/
theorem filtered_index_le {A : Type} [BEq A] [LawfulBEq A] (p : A→Bool)
    {xs : List A} {v : A} (hv : v∈xs.filter p) : (xs.filter p).idxOf v≤xs.idxOf v := by
  induction xs with
  | nil=>simp at hv
  | cons a xs ih=>
    by_cases h:a=v
    · subst a
      have hp : p v=true := (List.mem_filter.mp hv).2
      simp [hp]
    · have hb : (a==v)=false:=beq_eq_false_iff_ne.mpr h
      have hv' : v∈xs.filter p := by
        have H:=List.mem_filter.mp hv
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp H.1).resolve_left (Ne.symm h),H.2⟩
      have H:=ih hv'
      cases hp:p a <;> simp [hp,List.idxOf_cons,hb] <;> omega

theorem filtered_span {A : Type} [BEq A] [LawfulBEq A] (p : A→Bool)
    {xs : List A} {u v : A} (hu : u∈xs.filter p) (hv : v∈xs.filter p)
    (h : xs.idxOf u≤xs.idxOf v+w) : (xs.filter p).idxOf u≤(xs.filter p).idxOf v+w := by
  induction xs with
  | nil=>simp at hu
  | cons a xs ih=>
    by_cases hu0:a=u
    · subst a
      have hp : p u=true:=(List.mem_filter.mp hu).2
      simp [hp]
    · by_cases hv0:a=v
      · subst a
        have hp : p v=true:=(List.mem_filter.mp hv).2
        have hb : (v==u)=false:=beq_eq_false_iff_ne.mpr hu0
        have hu' : u∈xs.filter p := by
          have H:=List.mem_filter.mp hu
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp H.1).resolve_left (Ne.symm hu0),H.2⟩
        have H:=filtered_index_le p hu'
        simp [List.idxOf_cons,hb] at h
        simp [hp,List.idxOf_cons,hb]
        omega
      · have hb : (a==u)=false:=beq_eq_false_iff_ne.mpr hu0
        have hc : (a==v)=false:=beq_eq_false_iff_ne.mpr hv0
        have hu' : u∈xs.filter p := by
          have H:=List.mem_filter.mp hu
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp H.1).resolve_left (Ne.symm hu0),H.2⟩
        have hv' : v∈xs.filter p := by
          have H:=List.mem_filter.mp hv
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp H.1).resolve_left (Ne.symm hv0),H.2⟩
        have h' : xs.idxOf u≤xs.idxOf v+w:=by simp [List.idxOf_cons,hb,hc] at h;omega
        have H:=ih hu' hv' h'
        cases hp:p a <;> simp [hp,List.idxOf_cons,hb,hc] <;> omega
end HyperbolicBugma.ComponentFlood
