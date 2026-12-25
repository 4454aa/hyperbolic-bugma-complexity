import PlainSiteLabels
namespace HyperbolicBugma.WirePathTopology
open HyperbolicBugma.StripLayout HyperbolicBugma.MacroWireRoute HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.PackedWireList HyperbolicBugma.GadgetSource HyperbolicBugma.StripCrossingView
open HyperbolicBugma.AnnulusStageList (splice)
open HyperbolicBugma.FiniteRouteList
theorem splice_member {A:Type} {p:A} {xs ys:List A} (h:p∈splice xs ys):p∈xs∨p∈ys:=by
  induction xs with
  | nil=>exact Or.inr h
  | cons a xs ih=>
    cases xs with
    | nil=>exact Or.inr h
    | cons b bs=>
      simp only [splice,List.mem_cons] at h
      rcases h with he|h
      · exact Or.inl (List.mem_cons.mpr (Or.inl he))
      · rcases ih h with h|h
        · exact Or.inl (List.mem_cons.mpr (Or.inr h))
        · exact Or.inr h

theorem vertical_member {b:Nat} {w:Wire b} {q:Port} {p:Point}
    (hq:StripRoutes.End w q) (hp:p∈vertical (x q) 3 (row w-3)):V w p:=by
  obtain ⟨t,ht₁,ht₂,he⟩:=steps_member (fun r=>(x q,r)) (row w-3) 3 hp
  subst p
  exact ⟨StripRoutes.end_x hq,ht₁,by have :=(row_bounds w).1; omega⟩

theorem horizontal_member {b:Nat} {w:Wire b} {p:Point}
    (hp:p∈horizontal (x w.lo) (row w) (x w.hi-x w.lo)):H w p:=by
  obtain ⟨t,ht₁,ht₂,he⟩:=steps_member (fun r=>(r,row w)) (x w.hi-x w.lo) (x w.lo) hp
  subst p
  exact ⟨rfl,ht₁,by have :=w.ordered; omega⟩

theorem wire_path_member {b:Nat} {w:Wire b} {p:Point} (hp:p∈wirePath w):
    (∃ q,StripRoutes.End w q∧p∈stem q)∨H w p∨V w p:=by
  unfold wirePath at hp
  rcases splice_member hp with h|h
  · rcases splice_member h with h|h
    · rcases splice_member h with h|h
      · rcases splice_member h with h|h
        · exact Or.inl ⟨w.lo,Or.inl rfl,h⟩
        · exact Or.inr (Or.inr (vertical_member (Or.inl rfl) h))
      · exact Or.inr (Or.inl (horizontal_member h))
    · exact Or.inr (Or.inr (vertical_member (Or.inr rfl) (List.mem_reverse.mp h)))
  · exact Or.inl ⟨w.hi,Or.inr rfl,List.mem_reverse.mp h⟩

/-- Two distinct wires sharing a macro site either genuinely cross or
are attached to different sockets of the same device room. No other
geometric meeting of macro centerlines is possible. -/
theorem common_site {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w) {u v:PackedWire B} {p:Point}
    (hne:u≠v) (hu:p∈wirePath u.val) (hv:p∈wirePath v.val):
    Nonempty (CrossingAt B p)∨
      ∃ a b,StripRoutes.End u.val a∧StripRoutes.End v.val b∧a.block=b.block∧p=center a∧p=center b:=by
  have hd:=packed_disjoint hS B hne
  rcases wire_path_member hu with ⟨a,ha,ha'⟩|hh|hvert <;>
    rcases wire_path_member hv with ⟨b,hb,hb'⟩|hh'|hvert'
  · have hne':a≠b:=by intro he; subst b; exact StripRoutes.ends_disjoint hd ha hb
    have hblock:a.block=b.block:=by
      by_cases hn:a.block=b.block
      · exact hn
      · exact False.elim (stems_disjoint_blocks hn ha' hb')
    have hside:a.side≠b.side:=by intro he; apply hne';cases a;cases b;simp_all
    have hp:=stems_same_block hne' hblock ha' hb'
    exact Or.inr ⟨a,b,ha,hb,hblock,hp,by simpa [center,hblock] using hp⟩
  · exact False.elim (stem_no_horizontal ha' hh')
  · have hmeet:=stem_vertical_meet ha' hvert'
    exact False.elim (StripRoutes.ends_disjoint hd ha hmeet.1)
  · exact False.elim (stem_no_horizontal hb' hh)
  · exact False.elim (horizontal_disjoint hd hh hh')
  · exact Or.inl ⟨⟨u,v,hne,hh,hvert'⟩⟩
  · have hmeet:=stem_vertical_meet hb' hvert
    exact False.elim (StripRoutes.ends_disjoint hd hmeet.1 hb)
  · exact Or.inl ⟨⟨v,u,Ne.symm hne,hh',hvert⟩⟩
  · exact False.elim (vertical_disjoint hd hvert hvert')


theorem packed_lo_ne {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w) {u v:PackedWire B} (h:u≠v) : u.val.lo≠v.val.lo:=by
  intro he
  exact StripRoutes.ends_disjoint (packed_disjoint hS B h) (Or.inl rfl) (Or.inl he)

theorem crossSiteB_complete {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {p:Point} (C:CrossingAt B p) : crossSiteB hS B p=true:=by
  unfold crossSiteB
  apply List.any_eq_true.mpr
  refine ⟨C.horizontal,packed_mem hS B _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact decide_eq_true (C.h)
  · apply List.any_eq_true.mpr
    refine ⟨C.vertical,packed_mem hS B _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact decide_eq_true (packed_lo_ne hS B C.different)
    · exact decide_eq_true C.v

theorem plain_common_site {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w) {u v:PackedWire B} {p:Point}
    (hne:u≠v) (hu:p∈wirePath u.val) (hv:p∈wirePath v.val) (Hplain:siteRole hS B p=.plain):
      ∃ a b,StripRoutes.End u.val a∧StripRoutes.End v.val b∧a.block=b.block∧p=center a∧p=center b:=by
  rcases common_site hS B hne hu hv with ⟨⟨C⟩⟩|h
  · have hc:=crossSiteB_complete hS B C
    simp [siteRole,hc] at Hplain
    cases hl:lockSiteB B p <;> simp [hl] at Hplain
  · exact h

#print axioms common_site
end HyperbolicBugma.WirePathTopology
