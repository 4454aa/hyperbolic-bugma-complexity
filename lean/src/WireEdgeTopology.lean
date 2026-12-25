import GoalSiteFacts
import WireOwnedReach
namespace HyperbolicBugma.WireEdgeTopology
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.StripRoutes
open HyperbolicBugma.WirePathTopology HyperbolicBugma.StripCrossingView
open HyperbolicBugma.MetricDiscretization HyperbolicBugma.AnnulusStageList

theorem pair_splice {A:Type} {E:A→A→Prop} {a b c:A} {xs ys:List A}
    (R:Route E a b xs) (T:Route E b c ys) {p:A×A}
    (H:p∈pairs (splice xs ys)):p∈pairs xs∨p∈pairs ys:=by
  induction R with
  | single=>exact Or.inr H
  | @cons a x b xs he R ih=>
    obtain ⟨ls,hls⟩:∃ ls,xs=x::ls:=by cases R <;> exact ⟨_,rfl⟩
    subst xs
    have hhead:∃ zs,splice (x::ls) ys=x::zs:=by
      have rr:Route E x c (splice (x::ls) ys):=(splice_route R T).1
      have head {x y:A} {ls:List A} (rr:Route E x y ls):∃ zs,ls=x::zs:=by cases rr <;> exact ⟨_,rfl⟩
      exact head rr
    rw [splice_cons (by simp : x::ls≠[])] at H
    obtain ⟨zs,hzs⟩:=hhead
    rw [hzs] at H
    simp only [pairs,List.mem_cons] at H
    rcases H with rfl|H
    · exact Or.inl (by simp [pairs])
    · have hh:p∈pairs (splice (x::ls) ys):=by rwa [hzs]
      rcases ih T hh with h|h
      · exact Or.inl (by simp [pairs,h])
      · exact Or.inr h

theorem pair_wire_view {b:Nat} {w:Wire b} {p q:Point}
    (HP:(p,q)∈pairs (wirePath w)):
    (∃ a,End w a∧p∈stem a∧q∈stem a)∨(H w p∧H w q)∨(V w p∧V w q∧p.1=q.1):=by
  have hrow:3≤row w:=by have :=(row_bounds w).1;omega
  have h1:=stem_route w.lo
  have h2:=vertical_route_macro (x w.lo) 3 (row w-3)
  rw [show 3+(row w-3)=row w by omega] at h2
  have h3:=horizontal_route_macro (x w.lo) (row w) (x w.hi-x w.lo)
  rw [show x w.lo+(x w.hi-x w.lo)=x w.hi by have :=w.ordered;omega] at h3
  have h4:=vertical_route_macro (x w.hi) 3 (row w-3)
  rw [show 3+(row w-3)=row w by omega] at h4
  have h4':=reverse_route_macro h4
  have h5:=reverse_route_macro (stem_route w.hi)
  have R12:=(splice_route h1 h2).1
  have R123:=(splice_route R12 h3).1
  have R1234:=(splice_route R123 h4').1
  unfold wirePath at HP
  rcases pair_splice R1234 h5 HP with h|h
  · rcases pair_splice R123 h4' h with h|h
    · rcases pair_splice R12 h3 h with h|h
      · rcases pair_splice h1 h2 h with h|h
        · obtain ⟨hp,hq⟩:=pair_mem_endpoints h
          exact Or.inl ⟨w.lo,Or.inl rfl,hp,hq⟩
        · obtain ⟨hp,hq⟩:=pair_mem_endpoints h
          have hpa:=HyperbolicBugma.FiniteRouteList.steps_member (fun r=>(x w.lo,r)) (row w-3) 3 hp
          have hqa:=HyperbolicBugma.FiniteRouteList.steps_member (fun r=>(x w.lo,r)) (row w-3) 3 hq
          obtain ⟨_,_,_,he⟩:=hpa
          obtain ⟨_,_,_,he'⟩:=hqa
          exact Or.inr (Or.inr ⟨vertical_member (Or.inl rfl) hp,vertical_member (Or.inl rfl) hq,(congrArg Prod.fst he).trans (congrArg Prod.fst he').symm⟩)
      · obtain ⟨hp,hq⟩:=pair_mem_endpoints h
        exact Or.inr (Or.inl ⟨horizontal_member hp,horizontal_member hq⟩)
    · obtain ⟨hp,hq⟩:=pair_mem_endpoints h
      have hpa:=HyperbolicBugma.FiniteRouteList.steps_member (fun r=>(x w.hi,r)) (row w-3) 3 (List.mem_reverse.mp hp)
      have hqa:=HyperbolicBugma.FiniteRouteList.steps_member (fun r=>(x w.hi,r)) (row w-3) 3 (List.mem_reverse.mp hq)
      obtain ⟨_,_,_,he⟩:=hpa
      obtain ⟨_,_,_,he'⟩:=hqa
      exact Or.inr (Or.inr ⟨vertical_member (Or.inr rfl) (List.mem_reverse.mp hp),
        vertical_member (Or.inr rfl) (List.mem_reverse.mp hq),(congrArg Prod.fst he).trans (congrArg Prod.fst he').symm⟩)
  · obtain ⟨hp,hq⟩:=pair_mem_endpoints h
    exact Or.inl ⟨w.hi,Or.inr rfl,List.mem_reverse.mp hp,List.mem_reverse.mp hq⟩


theorem pair_distinct_wire {S:Instance} {w:Nat} (hS:Valid S) (B:Bandwidth S w)
    {u v:PackedWire B} {p q:Point}
    (hu:(p,q)∈pairs (wirePath u.val))
    (hv:(p,q)∈pairs (wirePath v.val) ∨ (q,p)∈pairs (wirePath v.val)):u=v:=by
  by_cases h:u=v
  · exact h
  · exfalso
    have hd:=packed_disjoint hS B h
    have he:GridEdge p q:=pair_route_edge (wire_route u.val) hu
    have hne:p≠q:=by intro hpq;subst q;unfold GridEdge at he;omega
    have hv':(∃ a,End v.val a∧p∈stem a∧q∈stem a)∨(H v.val p∧H v.val q)∨(V v.val p∧V v.val q∧p.1=q.1):=by
      rcases hv with hv|hv
      · exact pair_wire_view hv
      · rcases pair_wire_view hv with ⟨a,ha,hq,hp⟩|⟨hq,hp⟩|⟨hq,hp,hh⟩
        · exact Or.inl ⟨a,ha,hp,hq⟩
        · exact Or.inr (Or.inl ⟨hp,hq⟩)
        · exact Or.inr (Or.inr ⟨hp,hq,hh.symm⟩)
    rcases pair_wire_view hu with ⟨a,ha,hpa,hqa⟩|⟨hpa,hqa⟩|⟨hpa,hqa,heX⟩ <;>
      rcases hv' with ⟨b,hb,hpb,hqb⟩|⟨hpb,hqb⟩|⟨hpb,hqb,heX'⟩
    · have hne':a≠b:=by intro he;subst b;exact ends_disjoint hd ha hb
      have hblock:a.block=b.block:=by
        by_cases ht:a.block=b.block
        · exact ht
        · exact False.elim (stems_disjoint_blocks ht hpa hpb)
      exact hne ((stems_same_block hne' hblock hpa hpb).trans (stems_same_block hne' hblock hqa hqb).symm)
    · exact stem_no_horizontal hpa hpb
    · exact ends_disjoint hd ha (stem_vertical_meet hpa hpb).1
    · exact stem_no_horizontal hpb hpa
    · exact horizontal_disjoint hd hpa hpb
    · have hpq:p.2=q.2:=hpa.1.trans hqa.1.symm
      exact hne (Prod.ext heX' hpq)
    · exact ends_disjoint hd (stem_vertical_meet hpb hpa).1 hb
    · have hpq:p.2=q.2:=hpb.1.trans hqb.1.symm
      exact hne (Prod.ext heX hpq)
    · exact vertical_disjoint hd hpa hpb

end HyperbolicBugma.WireEdgeTopology
