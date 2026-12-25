import RawGaugeBasics
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.FinishFrame
set_option maxHeartbeats 2000000

theorem damage_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') {p:Nat} (hp:p<n) :
    Rel n off (damage g s p) (damage g' t p) := by
  rw [damage_eq,damage_eq,scan_global H G hp]
  let xs:=scan g s p
  change Rel n off (damageFrom s p xs) (damageFrom t p (relabelHearts id (heading off) xs))
  have hx:=scan_valid G H.1 hp
  simp only [damageFrom,head_relabel,last_relabel]
  cases he:xs.head? with
  | none=>simp [he];exact H
  | some z=>
    rcases z with ⟨q0,h0,id0⟩
    cases hl:xs.getLast? with
    | none=>simp [he,hl];exact H
    | some z=>
      rcases z with ⟨q,h,c⟩
      have Hq:=hx (q,h,c) (List.mem_of_getLast?_eq_some hl)
      have hlen : (relabelHearts id (heading off) xs).length=xs.length:=by simp [relabelHearts]
      have hpl:t.player=s.player:=H.2.2.2.1
      simp only [he,hl,Option.map_some,id_eq,hlen,hpl]
      dsimp only [Option.map]
      split
      · exact H
      · split
        · exact rel_write H Hq.1 Hq.2.1
        · split
          · split
            · exact rel_status (rel_clear (rel_clear H Hq.1) hp) 2
            · exact rel_clear (rel_clear H Hq.1) hp
          · exact rel_clear H Hq.1

def SettleRel (n:Nat) (off:Nat→Nat) (a b:MProd Nat State) : Prop :=
  a.fst=b.fst ∧ Rel n off a.snd b.snd

theorem settle_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {q:Nat} (hq:q<n) {a b:MProd Nat State} (H:SettleRel n off a b) :
    ∃ a' b',settleStep g q a=.yield a' ∧ settleStep g' q b=.yield b' ∧ SettleRel n off a' b' := by
  have hid:b.snd.cells[q]!.id=a.snd.cells[q]!.id:=related_id H.2.2.2 hq
  have hscan:=scan_global H.2 G hq
  unfold settleStep
  rw [hid,hscan]
  have he:(relabelHearts id (heading off) (scan g a.snd q)).isEmpty=(scan g a.snd q).isEmpty:=by
    unfold relabelHearts
    cases scan g a.snd q <;> rfl
  rw [he]
  by_cases h:enemy a.snd.cells[q]!.id=true
  · simp only [h,if_true]
    by_cases hs:(scan g a.snd q).isEmpty=true
    · simp only [hs,if_true]
      exact ⟨_,_,rfl,rfl,⟨H.1,rel_clear H.2 hq⟩⟩
    · simp only [hs,if_false]
      exact ⟨_,_,rfl,rfl,⟨by rw [H.1],H.2⟩⟩
  · simp only [h,if_false]
    exact ⟨_,_,rfl,rfl,H⟩

theorem settle_loop_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {xs:List Nat} (hx:∀ q∈xs,q<n) {a b:MProd Nat State} (H:SettleRel n off a b) :
    SettleRel n off (forIn (m:=Id) xs a (settleStep g)) (forIn (m:=Id) xs b (settleStep g')) := by
  induction xs generalizing a b with
  | nil=>exact H
  | cons q qs ih=>
    obtain ⟨a',b',ha,hb,H'⟩:=settle_global G (hx q (by simp)) H
    rw [List.forIn_cons,List.forIn_cons]
    simp only [ha,hb,bind,Pure.pure]
    exact ih (fun q h=>hx q (by simp [h])) H'

theorem settle_result_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {a b:MProd Nat State} (H:SettleRel n off a b) :
    Rel n off
    (if a.snd.cells[a.snd.player]!.id !=1 then {a.snd with status:=2}
      else if (scan g a.snd a.snd.player).isEmpty then {clear a.snd a.snd.player with status:=2}
      else if a.fst==0 then {a.snd with status:=1} else a.snd)
    (if b.snd.cells[b.snd.player]!.id !=1 then {b.snd with status:=2}
      else if (scan g' b.snd b.snd.player).isEmpty then {clear b.snd b.snd.player with status:=2}
      else if b.fst==0 then {b.snd with status:=1} else b.snd) := by
  have hpl:b.snd.player=a.snd.player:=H.2.2.2.2.1
  have hp:=H.2.1.2.1
  have hid:b.snd.cells[a.snd.player]!.id=a.snd.cells[a.snd.player]!.id:=related_id H.2.2.2 hp
  rw [hpl,hid,scan_global H.2 G hp,←H.1]
  have he:(relabelHearts id (heading off) (scan g a.snd a.snd.player)).isEmpty=(scan g a.snd a.snd.player).isEmpty:=by
    unfold relabelHearts
    cases scan g a.snd a.snd.player <;> rfl
  rw [he]
  split
  · exact rel_status H.2 2
  · split
    · exact rel_status (rel_clear H.2 hp) 2
    · split
      · exact rel_status H.2 1
      · exact H.2

theorem finish_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') :
    Rel n off (finish g s) (finish g' t) := by
  unfold finish
  simp only [Std.Range.forIn_eq_forIn_range',Id.run,bind,Pure.pure, Std.Range.size, Nat.add_zero, Nat.sub_zero, Nat.div_one, Nat.add_sub_cancel]
  change Rel n off _ _
  have hs:s.cells.size=n:=H.1.1
  have ht:t.cells.size=n:=H.2.1
  rw [hs,ht]
  exact settle_result_global G (settle_loop_global G (xs:=List.range' 0 n) (fun q h=>by simpa [List.mem_range'] using h)
    (a:=⟨0,s⟩) (b:=⟨0,t⟩) ⟨rfl,H⟩)
end HyperbolicBugma.RawGauge
