import LongLockLogic
import CellList
import GaugePlayerRegion
namespace HyperbolicBugma.LongLockLogic
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CellList
open HyperbolicBugma.CrossingTransport (poseFor sentinel)
open HyperbolicBugma.ReadAudit HyperbolicBugma.WriteFrame
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

private theorem bind_some' {A B : Type} {o : Option A} {f : A→Option B} {v : B}
    (h : o.bind f=some v) : ∃ a,o=some a ∧ f a=some v := by
  cases o with | none=>contradiction | some a=>exact ⟨a,rfl,h⟩

private theorem strip_guard' {A : Type} {c : Prop} [Decidable c] {o : Option A} {v : A}
    (h : (if c then none else o)=some v) : ¬c ∧ o=some v := by
  by_cases hc:c
  · rw [if_pos hc] at h
    contradiction
  · rw [if_neg hc] at h
    exact ⟨hc,h⟩

/-- Exact physical payload recovered from a successful long-lock exit.
All the original local inventory is read from the final real board. -/
theorem returnedStock_data {r t : Stock} {i j : Nat} {s : State}
    (he : returnedStock r i j s=some t) :
    ∃ v vh,step longGeometry s.player s.cells[s.player]!.h=some (v,vh) ∧
      scan longGeometry s s.player=[(v,vh,103)] ∧
      t.entities=residual s s.player v cells.length ∧
      t.entities.all (fun (q,id,_)=>q<255 && heart id)=true ∧ t.entities.length=11 := by
  unfold returnedStock at he
  obtain ⟨vh,hv,h1⟩:=bind_some' he
  rcases vh with ⟨v,vh⟩
  dsimp only at h1
  obtain ⟨hscan,h2⟩:=strip_guard' h1
  obtain ⟨eh,_,h3⟩:=bind_some' h2
  rcases eh with ⟨e,eh⟩
  dsimp only at h3
  obtain ⟨ah,_,h4⟩:=bind_some' h3
  rcases ah with ⟨a,ah⟩
  dsimp only at h4
  obtain ⟨_,h5⟩:=strip_guard' h4
  obtain ⟨hstock,h6⟩:=strip_guard' h5
  have hscan' : scan longGeometry s s.player=[(v,vh,103)] := by
    apply Classical.byContradiction
    intro hn
    apply hscan
    simp [hn]
  have hstock' : (residual s s.player v cells.length).all (fun (q,id,_)=>q<255 && heart id)=true ∧
      (residual s s.player v cells.length).length=11 := by
    simpa [Bool.or_eq_true,bne_iff_ne] using hstock
  have hent : t.entities=residual s s.player v cells.length := by
    by_cases hij:i=j
    · subst j
      simp only [beq_self_eq_true,if_true,Option.some.injEq] at h6
      subst t
      rfl
    · simp only [beq_iff_eq,hij,if_false] at h6
      obtain ⟨_,hh⟩:=strip_guard' h6
      injection hh with he'
      subst t
      rfl
  exact ⟨v,vh,hv,hscan',hent,by rw [hent]; exact hstock'.1,by rw [hent]; exact hstock'.2⟩

theorem scanAux_mem_entity {s : State} {xs : List (Nat×Nat)} {c : Option Nat}
    {q h id : Nat} (hm : (q,h,id)∈scanAux s xs c) :
    s.cells[q]!.id=id ∧ s.cells[q]!.h=h := by
  induction xs generalizing c with
  | nil=>simp [scanAux] at hm
  | cons a xs ih=>
    rcases a with ⟨p,d⟩
    simp only [scanAux] at hm
    split at hm
    · simp at hm
    · rename_i hOK
      simp only [List.mem_cons,Prod.mk.injEq] at hm
      rcases hm with he|he
      · obtain ⟨hp,hh,hi⟩:=he
        subst p
        subst d
        simp [hi]
        simp [Bool.or_eq_true,bne_iff_ne] at hOK
        exact hOK.1.2
      · split at he
        · exact ih he
        · simp at he

theorem scan_mem_entity {g : Geometry} {s : State} {p q h id : Nat}
    (hm : (q,h,id)∈scan g s p) : s.cells[q]!.id=id ∧ s.cells[q]!.h=h := by
  unfold scan at hm
  dsimp only at hm
  split at hm
  · exact scanAux_mem_entity hm
  · simp at hm

theorem residual_mem {s : State} {p v n : Nat} {o : Object}
    (hm : o∈residual s p v n) :
    o.1<n ∧ o.1≠p ∧ o.1≠v ∧ s.cells[o.1]!.id≠0 ∧
      o.2.1=s.cells[o.1]!.id ∧ o.2.2=s.cells[o.1]!.h := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hm
  simp [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at hq
  exact ⟨hq.1,hq.2.1.1,hq.2.1.2,hq.2.2,rfl,rfl⟩

theorem residual_cell {s : State} {p v n q : Nat}
    (hq : q<n) (hp : q≠p) (hv : q≠v) :
    objectCell (residual s p v n) q = mapEntity (fun _=>0) q s.cells[q]! ∨
    (objectCell (residual s p v n) q).id=s.cells[q]!.id ∧
      (objectCell (residual s p v n) q).h=s.cells[q]!.h := by
  by_cases hz:s.cells[q]!.id=0
  · left
    rw [objectCell_absent (fun o ho he=>by
      have hm:=residual_mem ho
      rw [he] at hm
      exact hm.2.2.2.1 hz)]
    simp [mapEntity,hz]
    rfl
  · right
    let o : Object := (q,s.cells[q]!.id,s.cells[q]!.h)
    have hm : o∈residual s p v n := by
      unfold residual
      apply List.mem_map.mpr
      refine ⟨q,?_,rfl⟩
      simp [hq,hp,hv,hz]
    rw [objectCell_present hm rfl (fun a ha he=>by
      have h:=residual_mem ha
      rw [he] at h
      rcases a with ⟨x,id,h'⟩
      simp only at he h
      simp [objEntity,o,h.2.2.2.2.1,h.2.2.2.2.2,hz])]
    simp [objEntity,o,hz]

end HyperbolicBugma.LongLockLogic
