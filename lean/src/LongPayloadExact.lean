import LongTerminalStock
import GuardStepAudit19
import DamageFrame
namespace HyperbolicBugma.LongLockLogic
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CellList
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardGeometry HyperbolicBugma.GlobalGeometry
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

def returnPayload (s : State) (t : Stock) (v vh : Nat) : List Object :=
  t.entities ++ [(s.player,1,s.cells[s.player]!.h),(v,103,vh)]

theorem mapEntity_zero_idempotent (q : Nat) (a : Entity) :
    mapEntity (fun _=>0) q (mapEntity (fun _=>0) q a)=mapEntity (fun _=>0) q a := by
  cases a with
  | mk id h=>
    by_cases hz:id=0 <;> simp [mapEntity,heading,hz]

theorem returned_payload_exact {r t : Stock} {i j : Nat} {s : State}
    (he : returnedStock r i j s=some t) (hp : s.cells[s.player]!.id=1) :
    ∃ v vh,step longGeometry s.player s.cells[s.player]!.h=some (v,vh) ∧
      s.cells[v]!.id=103 ∧ s.cells[v]!.h=vh ∧ v≠s.player ∧
      (∀ q,q<cells.length→
        mapEntity (fun _=>0) q (objectCell (returnPayload s t v vh) q)=
        mapEntity (fun _=>0) q s.cells[q]!) ∧
      (∀ o∈t.entities,o.1<255 ∧ heart o.2.1=true) := by
  obtain ⟨v,vh,hstep,hscan,hent,hall,_⟩:=returnedStock_data he
  have hmem : (v,vh,103)∈scan longGeometry s s.player := by simp [hscan]
  obtain ⟨hvid,hvh⟩:=scan_mem_entity hmem
  have hvp : v≠s.player := by
    intro he
    rw [he,hp] at hvid
    contradiction
  refine ⟨v,vh,hstep,hvid,hvh,hvp,?_,?_⟩
  · intro q hq
    unfold returnPayload objectCell
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases hep:q=s.player
    · subst q
      simp [readObj,objEntity,hvp,hp,mapEntity,heading]
    by_cases hev:q=v
    · subst q
      simp [readObj,objEntity,hvp,hvid,hvh,mapEntity,heading]
    · have hps : s.player≠q := Ne.symm hep
      have hvs : v≠q := Ne.symm hev
      simp [readObj,hps,hvs]
      change mapEntity (fun _=>0) q (objectCell t.entities q)=mapEntity (fun _=>0) q s.cells[q]!
      rw [hent]
      rcases residual_cell hq hep hev with h|h
      · rw [h,mapEntity_zero_idempotent]
      · have heq : objectCell (residual s s.player v cells.length) q=s.cells[q]! := by
          generalize ha:objectCell (residual s s.player v cells.length) q=a at h ⊢
          generalize hb:s.cells[q]! = b at h ⊢
          cases a; cases b; simp_all
        rw [heq]
  · intro o ho
    have hh:=List.all_eq_true.mp hall o ho
    rcases o with ⟨q,id,h⟩
    simpa [Bool.and_eq_true,decide_eq_true_eq] using hh

/-- Exact long protected region has only physical board cells (not the remote
sentinel); the finite check is solely coordinate-index membership. -/
def lockRegionBoundCheck : Bool :=
  (List.range lockFrames.size).all (fun q=>!lockR19 q || q<cells.length)
set_option maxHeartbeats 0 in
theorem lockRegionBound_verified : lockRegionBoundCheck=true := by native_decide

theorem lockRegionBound {q : Nat} (hq : lockR19 q=true) : q<cells.length := by
  have hh:=List.all_eq_true.mp lockRegionBound_verified q (List.mem_range.mpr (lockR19_in hq))
  simpa [hq] using hh

/-- The physical output of a protected long-lock frame is exactly the
returned stock plus the final two-cell carrier, on every cell of its region.
Remote cells are retained by moduleRel separately. -/
theorem returned_chart_payload {r t : Stock} {i j : Nat} {s T : State} {f : Nat→Nat}
    (he : returnedStock r i j s=some t) (hl : sourceLive lockR19 s)
    (hm : related (fun q=>lockR19 q=true) f (fun _=>0) s T) :
    ∃ v vh,step longGeometry s.player s.cells[s.player]!.h=some (v,vh) ∧
      (∀ q, lockR19 q=true→T.cells[f q]! = 
        mapEntity (fun _=>0) q (objectCell (returnPayload s t v vh) q)) := by
  obtain ⟨v,vh,hstep,_,_,_,hpayload,_⟩:=returned_payload_exact he hl.2.1
  refine ⟨v,vh,hstep,?_⟩
  intro q hq
  have h:=(hm.1 q hq).2.2
  exact h.trans (hpayload q (lockRegionBound hq)).symm

end HyperbolicBugma.LongLockLogic
