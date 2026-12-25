import RestrictedFollow
namespace HyperbolicBugma.RestrictedTransition
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep
open HyperbolicBugma.RestrictedEvents HyperbolicBugma.RestrictedFollow HyperbolicBugma.RestrictedFinish

def typedSplit {n:Nat} (g:FullRules.Geometry n) (old:FullState.State n) (d:Facing) : Option (FullState.State n) := do
  if old.terminal != 0 then none else do
    let p:=old.player
    let h:=heading old p
    let port:=face (h.val+d.val)
    let (q,td)←g.step p port
    let stack:=FullRules.scan g old p
    let s←if heart (idAt old q) then
      (FullRules.pushPlan g old q td).map (FullRules.commitPush old)
      else some old
    if enemy (idAt s q) then some (FullRules.finish g (FullRules.combat g s q d))
    else if idAt s q==0 then
      let nh:=face (td.val+4-d.val)
      let s:={writeId (clear s p) q 1 nh with player:=q}
      if d==0 then some (FullRules.finish g s)
      else
        let r←forIn (m:=Option) [:stack.length] (⟨[],s⟩:FollowEquiv.RawAcc n)
          (FollowEquiv.rawEntry g stack (FullRules.ray g q nh) p port h d)
        some (FullRules.finish g r.2)
    else none

theorem typedSplit_eq {n:Nat} (g:FullRules.Geometry n) (Hfloor:∀ p,g.floor p=none)
    (s:FullState.State n) (d:Facing) :
    FullRules.transition g s d=typedSplit g s d := by
  unfold FullRules.transition typedSplit
  by_cases hs:s.terminal=0
  · simp only [bne_iff_ne,hs,ne_eq,not_true,if_false]
    cases hp:g.step s.player (face ((heading s s.player).val+d.val)) with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,td⟩
      simp only [hp,bind,Option.bind,Pure.pure]
      by_cases hh:heart (idAt s q)=true
      · simp [hh]
        cases hP:FullRules.pushPlan g s q td with
        | none=>rfl
        | some ps=>
          simp only [hP,Option.map_some,bind,Option.bind,Pure.pure]
          by_cases he:enemy (idAt (FullRules.commitPush s ps) q)=true
          · simp [he,Hfloor]
          · simp [he]
            by_cases hz:idAt (FullRules.commitPush s ps) q=0
            · simp [hz,Hfloor]
              by_cases hd:d=0
              · simp [hd]
              · simp [hd,Hfloor]
                congr 2
                funext k r
                unfold FollowEquiv.rawEntry
                simp only [bind,Option.bind,Pure.pure]
                cases hh1:(FullRules.scan g s s.player)[k]? with
                | none=>rfl
                | some z=>
                  rcases z with ⟨a,ah,id⟩
                  simp only [hh1]
                  cases ht:(FullRules.ray g q (face (td.val+4-d.val)))[k]? with
                  | none=>rfl
                  | some y=>
                    rcases y with ⟨b,bh⟩
                    simp only [ht,Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,ne_eq,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
                    split
                    · rfl
                    · cases he:FullRules.sweepApply g r.snd a b (if d=2 then FullRules.axialEvents g a b ah else g.sweep s.player (face ((heading s s.player).val+d.val)) (heading s s.player) (k+1)) with
                      | none=>rfl
                      | some z=>cases z; rfl
            · simp [hz]
      · simp [Bool.eq_false_iff.mpr hh]
        by_cases he:enemy (idAt s q)=true
        · simp [he,Hfloor]
        · simp [he]
          by_cases hz:idAt s q=0
          · simp [hz,Hfloor]
            by_cases hd:d=0
            · simp [hd]
            · simp [hd,Hfloor]
              congr 2
              funext k r
              unfold FollowEquiv.rawEntry
              simp only [bind,Option.bind,Pure.pure]
              cases hh1:(FullRules.scan g s s.player)[k]? with
              | none=>rfl
              | some z=>
                rcases z with ⟨a,ah,id⟩
                simp only [hh1]
                cases ht:(FullRules.ray g q (face (td.val+4-d.val)))[k]? with
                | none=>rfl
                | some y=>
                  rcases y with ⟨b,bh⟩
                  simp only [ht,Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,ne_eq,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
                  split
                  · rfl
                  · cases he:FullRules.sweepApply g r.snd a b (if d=2 then FullRules.axialEvents g a b ah else g.sweep s.player (face ((heading s s.player).val+d.val)) (heading s s.player) (k+1)) with
                    | none=>rfl
                    | some z=>cases z; rfl
          · simp [hz]
  · simp [hs]

inductive MoveRel {n:Nat} : Option Game.State→Option (FullState.State n)→Prop where
  | none : MoveRel none none
  | some {s t} : Rel s t→goodState n s→MoveRel (some s) (some t)

theorem good_player {n:Nat} {s:Game.State} (H:goodState n s) (p:Fin n) :
    goodState n {s with player:=p.val} := ⟨H.1,p.isLt,H.2.2.1,H.2.2.2⟩

theorem combat_exact {g:Game.Geometry} (Hg:StepSafe g) {s:Game.State} {t:FullState.State g.rows.size}
    (H:Rel s t) (Hgood:goodState g.rows.size s)
    (q:Fin g.rows.size) (d:Facing) (he:Game.enemy s.cells[q.val]!.id=true) :
    Rel (if s.cells[q.val]!.id==11 then Game.damage g (Game.damage g s q.val) s.player
      else Game.damage g s q.val) (FullRules.combat (adaptGeometry g) t q d) ∧
    goodState g.rows.size (if s.cells[q.val]!.id==11 then Game.damage g (Game.damage g s q.val) s.player
      else Game.damage g s q.val) := by
  have Hdam:=damage_exact Hg H Hgood q
  have hcase:s.cells[q.val]!.id=11∨s.cells[q.val]!.id=21:=by
    simpa [Game.enemy,Bool.or_eq_true,beq_iff_eq] using he
  rcases hcase with h|h
  · have hh:idAt t q=11:=(RestrictedStateRel.id_eq H q).trans h
    unfold FullRules.combat FullRules.effectiveEnemy
    simp [hh,h,H.player,Id.run,bind,Pure.pure]
    exact damage_exact Hg Hdam.1 Hdam.2 t.player
  · have hh:idAt t q=21:=(RestrictedStateRel.id_eq H q).trans h
    unfold FullRules.combat FullRules.effectiveEnemy
    simp [hh,h,Id.run,bind,Pure.pure]
    exact Hdam

end HyperbolicBugma.RestrictedTransition
