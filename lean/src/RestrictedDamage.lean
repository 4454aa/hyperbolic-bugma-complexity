import RestrictedScanBridge
namespace HyperbolicBugma.RestrictedDamage
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.FullBridge HyperbolicBugma

theorem allowed_write {id:Nat} {h:Facing} (H:id=0∨id=1∨Game.heart id=true∨Game.enemy id=true) :
    allowedEntity ⟨id,if id=0 then 0 else h.val⟩ := by
  refine ⟨H,by split <;> simp [h.isLt],?_⟩
  intro he; change id=0 at he; simp [he]

theorem good_write {n:Nat} {s:Game.State} (H:goodState n s) (p:Fin n) (id:Nat) (h:Facing)
    (Ha:allowedEntity ⟨id,if id=0 then 0 else h.val⟩) :
    goodState n (Game.write s p.val id h.val) := by
  refine ⟨by simpa [WriteFrame.write_size] using H.1,H.2.1,H.2.2.1,?_⟩
  intro q hq
  have hq':q<s.cells.size:=H.1.symm ▸ hq
  by_cases he:q=p.val
  · subst q
    rw [WriteFrame.write_read hq',if_pos rfl]
    exact Ha
  · rw [WriteFrame.write_outside hq' (Ne.symm he)]
    exact H.2.2.2 q hq

theorem good_clear {n:Nat} {s:Game.State} (H:goodState n s) (p:Fin n) :
    goodState n (Game.clear s p.val) :=
  good_write H p 0 0 (allowed_write (Or.inl rfl))

theorem good_terminal {n:Nat} {s:Game.State} (H:goodState n s) (p:Fin 3) :
    goodState n {s with status:=p.val} := ⟨H.1,H.2.1,p.isLt,H.2.2.2⟩

theorem scanAux_heart {n:Nat} {s:FullState.State n} {ray:List (Fin n×Facing)} {color:Option Nat}
    {x:FullRules.HeartEntry n} (H:x∈FullRules.scanAux s ray color) :
    FullState.heart x.2.2=true := by
  induction ray generalizing color with
  | nil=>simp [FullRules.scanAux] at H
  | cons v vs ih=>
    rcases v with ⟨q,h⟩
    simp only [FullRules.scanAux] at H
    split at H
    · simp at H
    · rename_i hh
      simp only [List.mem_cons] at H
      rcases H with he|he
      · subst x
        by_cases Hh:FullState.heart (idAt s q)=true
        · exact Hh
        · simp [Bool.eq_false_iff.mpr Hh] at hh
      · split at he
        · exact ih he
        · simp at he

theorem scan_heart {g:FullRules.Geometry n} {s:FullState.State n} {p:Fin n}
    {x:FullRules.HeartEntry n} (H:x∈FullRules.scan g s p) :
    FullState.heart x.2.2=true := by
  unfold FullRules.scan at H
  split at H
  · exact scanAux_heart H
  · simp at H

/-- Damage against a restricted real state commutes with full original
engine rules. Purple flags do not occur in the reduction. -/
theorem damage_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (Hgood:goodState g.rows.size s) (p:Fin g.rows.size) :
    Rel (Game.damage g s p.val) (FullRules.damage (adaptGeometry g) t p false) ∧
    goodState g.rows.size (Game.damage g s p.val) := by
  have Hscan:=scan_exact Hg H Hgood p
  unfold Game.damage FullRules.damage
  rw [←Hscan]
  dsimp only
  generalize hxs : FullRules.scan (adaptGeometry g) t p=xs
  rw [List.head?_map,List.getLast?_map]
  cases hh:xs.head? with
  | none=>simpa [hh] using And.intro H Hgood
  | some x=>
    cases hl:xs.getLast? with
    | none=>simpa [hh,hl] using And.intro H Hgood
    | some y=>
      rcases x with ⟨q0,h0,id0⟩
      rcases y with ⟨q,h,id⟩
      simp [hh,hl,Option.map,forgetHeart]
      by_cases he:id0=131
      · simpa [he] using And.intro H Hgood
      · simp [he]
        by_cases Hlt:1<id%10
        · simp [Hlt]
          have hy : (q,h,id)∈xs:=List.mem_of_getLast? hl
          have Hheart:FullState.heart id=true:=scan_heart (hxs.symm ▸ hy)
          have Hheart':Game.heart (id-1)=true:=by
            rw [←heart_eq]
            exact HyperbolicBugma.FullIdProof.heart_damage Hheart (by omega)
          have Ha:=allowed_write (id:=id-1) (h:=h) (Or.inr (Or.inr (Or.inl Hheart')))
          exact ⟨state_write H q (id-1) h Ha,good_write Hgood q (id-1) h Ha⟩
        · simp [Hlt]
          have Hc:=state_clear H q
          have Gc:=good_clear Hgood q
          by_cases Hlen:xs.length=1
          · simp [Hlen]
            by_cases Hp:p=t.player
            · have Hpp:p.val=s.player:=by rw [H.player,Hp]
              simp [Hpp,Hp,H.player,H.invincible]
              simpa only [Hp] using And.intro (state_terminal_change (state_clear Hc p) (2:Fin 3))
                (good_terminal (good_clear Gc p) (2:Fin 3))
            · have Hpp:p.val≠s.player:=fun he=>Hp (Fin.ext (he.trans H.player))
              simp [Hp,Hpp]
              exact ⟨state_clear Hc p,good_clear Gc p⟩
          · simp [Hlen]
            exact ⟨Hc,Gc⟩

end HyperbolicBugma.RestrictedDamage
