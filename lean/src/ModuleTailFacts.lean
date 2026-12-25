import ModuleTailAudit
import ModuleCutGeometry
import LockedInventory

namespace HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

theorem tail_facts {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)} {lo p j h a ah : Nat}
    (H:tailAudit g R poses lo=true)
    (hc:poses.findIdx? (fun q=>q.1==p)=some j) (hh:h<4)
    (hs:step g p h=some (a,ah)) :
    lo≤p ∧ lo≤a ∧ (∀ b bh,step g a ah=some (b,bh)→R b=true ∧ lo≤b ∧ b≠p ∧ b≠a) := by
  obtain ⟨hj,hp⟩:=generic_cut_index hc
  have hm:=List.all_eq_true.mp H poses[j]! (by rw [getElem!_pos poses j hj]; exact List.getElem_mem _)
  change (decide (lo≤(poses[j]!).1) && (List.range 4).all (fun h=> match step g (poses[j]!).1 h with | none=>true | some (a,ah)=>decide (lo≤a) && match step g a ah with | none=>true | some (b,_)=>R b && decide (lo≤b ∧ b≠(poses[j]!).1 ∧ b≠a)))=true at hm
  rw [hp] at hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  have h2:=List.all_eq_true.mp hm.2 h (List.mem_range.mpr hh)
  rw [hs] at h2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
  refine ⟨hm.1,h2.1,?_⟩
  intro b bh hb
  simpa [hb,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h2.2

theorem stock_facts {r : Stock} (hr:r∈inventory) {o : Object} (ho:o∈r.entities) :
    o.1<255 ∧ heart o.2.1=true := by
  have h1:=List.all_eq_true.mp stock_audit r hr
  simpa [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h1 o ho

theorem sentinel_facts {g : Geometry} {R : Nat→Bool} {e eh v vh : Nat}
    (H:sentinelAudit g R=true) (he:poseFor g sentinel=some (e,eh)) (hv:step g e eh=some (v,vh)) :
    R e=false ∧ R v=false := by
  simpa [sentinelAudit,he,hv,Bool.and_eq_true] using H

theorem parked_tail_empty {r : Stock} (hr:r∈inventory) {q : Nat} (hq:255≤q) :
    parked r.entities q=default := by
  have he : objectCell r.entities q=default :=
    objectCell_absent (fun o ho he=>by have H:=(stock_facts hr ho).1;omega)
  simp [parked,he]
  rfl

theorem heart_no_enemy {id : Nat} (h:heart id=true) : enemy id=false := by
  unfold enemy heart at *
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  omega

theorem fold_no_enemy {xs : List Object} {q : Nat} {a : Entity}
    (ha:enemy a.id=false) (hx:∀ o∈xs,enemy o.2.1=false) :
    enemy (xs.foldl (readObj q) a).id=false := by
  induction xs generalizing a with
  | nil=>exact ha
  | cons o xs ih=>
    rw [List.foldl_cons]
    apply ih
    · unfold readObj
      split
      · exact hx o (by simp)
      · exact ha
    · intro b hb;exact hx b (by simp [hb])

theorem parked_no_enemy {r : Stock} (hr:r∈inventory) (q : Nat) :
    enemy (parked r.entities q).id=false := by
  unfold parked mapEntity objectCell
  exact fold_no_enemy (by decide) (fun o ho=>heart_no_enemy (stock_facts hr ho).2)

theorem long_stationary_tail {L : Layout} {stocks : Nat→Stock}
    (hw:∀ i,stocks i∈inventory) {i q e eh v vh : Nat}
    (hr:L.localRegion i q=true) (hq:255≤q) :
    stationary L Stock.entities stocks e eh v vh (L.address i q)=none := by
  simp [stationary,L.owner_complete hr,parked_tail_empty (hw i) hq,normalizedOption]
  rfl

theorem long_stationary_goal {L : Layout} {stocks : Nat→Stock} {g : Geometry}
    {e eh v vh : Nat}
    (hw:∀ i,stocks i∈inventory)
    (hp:0<g.rows.size) (he:e<g.rows.size) (hv:v<g.rows.size) (hev:e≠v)
    (hE:L.owner e=none) (hV:L.owner v=none)
    (hstep:step g e eh=some (v,vh)) :
    StockBoardCore.StockGoal g (stationary L Stock.entities stocks e eh v vh) e eh v vh :=
  stationary_goal L Stock.entities hp he hv hev hE hV hstep (fun i p=>parked_no_enemy (hw i) p)

end HyperbolicBugma.ModuleTailFacts
