import RestrictedPush
import FinishFrame

namespace HyperbolicBugma.RestrictedFinish
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma

theorem allowed_not_special {x:Game.Entity} (H:allowedEntity x) : x.id≠17 ∧ x.id≠18 := by
  rcases H.1 with h|h|h|h
  · omega
  · omega
  · simp only [Game.heart,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h;omega
  · simp only [Game.enemy,Bool.or_eq_true,beq_iff_eq] at h;omega

def fullSettleStep {n:Nat} (g:FullRules.Geometry n) (q:Fin n) (r:MProd Nat (FullState.State n)) :
    ForInStep (MProd Nat (FullState.State n)) :=
  if !FullState.enemy (idAt r.2 q) then .yield r
  else if idAt r.2 q==17 || idAt r.2 q==18 then
    if (FullRules.scan g r.2 q).isEmpty then .yield ⟨r.1+1,r.2⟩
    else .yield ⟨r.1+1,writeId r.2 q (if idAt r.2 q==17 then 16 else 25) (heading r.2 q)⟩
  else if !(FullRules.scan g r.2 q).isEmpty then .yield ⟨r.1+1,r.2⟩
  else .yield ⟨r.1,clear r.2 q⟩

def settlePairRel {n:Nat} (a:MProd Nat Game.State) (b:MProd Nat (FullState.State n)) : Prop :=
  a.1=b.1 ∧ Rel a.2 b.2 ∧ goodState n a.2

theorem list_loop {g:Game.Geometry} (Hg:StepSafe g)
    (qs:List (Fin g.rows.size)) {a:MProd Nat Game.State} {b:MProd Nat (FullState.State g.rows.size)}
    (H:settlePairRel a b) :
    settlePairRel (forIn (m:=Id) (qs.map Fin.val) a (FinishFrame.settleStep g))
      (forIn (m:=Id) qs b (fullSettleStep (adaptGeometry g))) := by
  induction qs generalizing a b with
  | nil=>exact H
  | cons q qs ih=>
    obtain ⟨He,Hrel,Hgood⟩:=H
    have hnot:=allowed_not_special (Hgood.2.2.2 q.val q.isLt)
    have hscan:=scan_exact Hg Hrel Hgood q
    have hEmpty : (FullRules.scan (adaptGeometry g) b.2 q).isEmpty=(Game.scan g a.2 q.val).isEmpty := by
      rw [←hscan]
      cases FullRules.scan (adaptGeometry g) b.2 q <;> rfl
    have hen:=enemy_eq (Hgood.2.2.2 q.val q.isLt)
    simp only [List.map_cons,List.forIn_cons,fullSettleStep,FinishFrame.settleStep,RestrictedStateRel.id_eq Hrel,hen,hEmpty]
    by_cases Hene:Game.enemy a.2.cells[q.val]!.id=true
    · simp [Hene,hnot.1,hnot.2]
      by_cases Hclear:Game.scan g a.2 q.val=[]
      · simp [Hclear,bind]
        simpa using ih (a:=⟨a.1,Game.clear a.2 q.val⟩) (b:=⟨b.1,clear b.2 q⟩) ⟨He,state_clear Hrel q,good_clear Hgood q⟩
      · simp [Hclear,bind]
        simpa using ih (a:=⟨a.1+1,a.2⟩) (b:=⟨b.1+1,b.2⟩) ⟨by simp [He],Hrel,Hgood⟩
    · simp [Bool.eq_false_iff.mpr Hene,bind]
      simpa using ih ⟨He,Hrel,Hgood⟩

theorem finRange_map_val (n:Nat) : (List.finRange n).map Fin.val=List.range' 0 n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_finRange,List.getElem_range']



def finishTail (g:Game.Geometry) (r:MProd Nat Game.State) : Game.State :=
  if r.2.cells[r.2.player]!.id != 1 then {r.2 with status:=2}
  else if (Game.scan g r.2 r.2.player).isEmpty then {Game.clear r.2 r.2.player with status:=2}
  else if r.1==0 then {r.2 with status:=1} else r.2

def fullFinishTail {n:Nat} (g:FullRules.Geometry n) (r:MProd Nat (FullState.State n)) : FullState.State n := Id.run do
  let mut t := r.2
  if idAt t t.player != 1 then return {t with terminal:=2}
  if !(FullRules.scan g t t.player).isEmpty then t := {t with invincible:=0}
  else if t.invincible==0 then return {clear t t.player with terminal:=2}
  if r.1==0 then return {t with terminal:=1}
  return t

theorem finish_eq (g:Game.Geometry) (s:Game.State) :
    Game.finish g s=finishTail g
      (forIn (m:=Id) (List.range' 0 s.cells.size) (⟨0,s⟩:MProd Nat Game.State) (FinishFrame.settleStep g)) := by
  unfold Game.finish
  simp only [Std.Range.forIn_eq_forIn_range',Id.run,bind,Pure.pure,Std.Range.size,Nat.add_zero,Nat.sub_zero,Nat.div_one,Nat.add_sub_cancel]
  unfold finishTail FinishFrame.settleStep
  generalize he:forIn (m:=Id) (List.range' 0 s.cells.size) (⟨0,s⟩ : MProd Nat Game.State) _ =r
  cases r; rfl

theorem full_finish_eq {n:Nat} (g:FullRules.Geometry n) (t:FullState.State n) :
    FullRules.finish g t=fullFinishTail g
      (forIn (m:=Id) (List.finRange n) (⟨0,t⟩:MProd Nat (FullState.State n)) (fullSettleStep g)) := by
  unfold FullRules.finish
  rfl

theorem finishTail_exact {g:Game.Geometry} (Hg:StepSafe g)
    {a:MProd Nat Game.State} {b:MProd Nat (FullState.State g.rows.size)}
    (H:settlePairRel a b) :
    Rel (finishTail g a) (fullFinishTail (adaptGeometry g) b) ∧
      goodState g.rows.size (finishTail g a) := by
  obtain ⟨He,Hrel,Hgood⟩:=H
  have Hid:=RestrictedStateRel.id_eq Hrel b.2.player
  have Hscan:=scan_exact Hg Hrel Hgood b.2.player
  have Hempty : (FullRules.scan (adaptGeometry g) b.2 b.2.player).isEmpty=
      (Game.scan g a.2 b.2.player.val).isEmpty := by
    rw [←Hscan]
    cases FullRules.scan (adaptGeometry g) b.2 b.2.player <;> rfl
  unfold finishTail fullFinishTail
  simp only [Id.run,bind,Pure.pure,Hrel.player,Hid,Hempty,He,Hrel.invincible]
  by_cases hp:a.2.cells[b.2.player.val]!.id=1
  · simp [hp]
    by_cases hs:Game.scan g a.2 b.2.player.val=[]
    · simp [hs]
      simpa [Hrel.player] using And.intro (state_terminal_change (state_clear Hrel b.2.player) (2:Fin 3))
        (good_terminal (good_clear Hgood b.2.player) (2:Fin 3))
    · simp [hs]
      have hnorm : {b.2 with invincible:=0}=b.2 := by
        cases b with
        | mk live t =>
          have hi:t.invincible=0:=Hrel.invincible
          cases t; simp_all
      rw [hnorm]
      by_cases hn:b.1=0
      · simp [hn]
        simpa only [Hrel.player,Hrel.invincible] using And.intro (state_terminal_change Hrel (1:Fin 3)) (good_terminal Hgood (1:Fin 3))
      · simp [hn]
        exact ⟨Hrel,Hgood⟩
  · simp [hp]
    simpa only [Hrel.player,Hrel.invincible] using And.intro (state_terminal_change Hrel (2:Fin 3)) (good_terminal Hgood (2:Fin 3))

theorem finish_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (Hgood:goodState g.rows.size s) :
    Rel (Game.finish g s) (FullRules.finish (adaptGeometry g) t) ∧
      goodState g.rows.size (Game.finish g s) := by
  have Hpair:settlePairRel (⟨0,s⟩:MProd Nat Game.State) (⟨0,t⟩:MProd Nat (FullState.State g.rows.size)) :=
    ⟨rfl,H,Hgood⟩
  have Hloop:=list_loop Hg (List.finRange g.rows.size) Hpair
  rw [finRange_map_val] at Hloop
  rw [finish_eq,full_finish_eq,H.size]
  exact finishTail_exact Hg Hloop

end HyperbolicBugma.RestrictedFinish
