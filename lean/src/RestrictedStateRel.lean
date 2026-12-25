import RestrictedEncoding
namespace HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma

structure Rel {n:Nat} (s:Game.State) (t:FullState.State n) : Prop where
  size : s.cells.size=n
  player : s.player=t.player.val
  terminal : s.status=t.terminal.val
  theme : t.theme=0
  invincible : t.invincible=0
  read : ∀ q:Fin n,decodeEntity (get t q)=s.cells[q.val]!

theorem from_stateOf {n:Nat} {s:Game.State} {t:FullState.State n}
    (Hg:goodState n s) (Hs:FullBridge.stateOf n s=some t) : Rel s t := by
  obtain ⟨u,hu,hp,ht,hth,hi,hread⟩:=stateOf_good Hg
  have he:=Option.some.inj (hu.symm.trans Hs)
  subst u
  exact ⟨Hg.1,hp.symm,ht.symm,hth,hi,hread⟩

theorem id_eq {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t) (q:Fin n) :
    idAt t q=s.cells[q.val]!.id := congrArg Game.Entity.id (H.read q)
theorem heading_eq {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t) (q:Fin n) :
    (heading t q).val=s.cells[q.val]!.h := congrArg Game.Entity.h (H.read q)

theorem state_player_change {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t) (p:Fin n) :
    Rel {s with player:=p.val} {t with player:=p} :=
  ⟨H.size,rfl,H.terminal,H.theme,H.invincible,H.read⟩

theorem state_terminal_change {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t) (p:Fin 3) :
    Rel {s with status:=p.val} {t with terminal:=p} :=
  ⟨H.size,H.player,rfl,H.theme,H.invincible,H.read⟩

/-- Real state writes commute with the finite typed board, including
empty-cell heading normalization. -/
theorem state_write {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t)
    (p:Fin n) (id:Nat) (h:Facing)
    (Hallowed:allowedEntity ⟨id,if id=0 then 0 else h.val⟩) :
    Rel (Game.write s p.val id h.val) (FullState.writeId t p id h) := by
  refine ⟨by simpa [Game.write] using H.size,H.player,H.terminal,H.theme,H.invincible,?_⟩
  intro q
  have hb:q.val<s.cells.size:=H.size.symm ▸ q.isLt
  have hp:p.val<s.cells.size:=H.size.symm ▸ p.isLt
  by_cases hq:q=p
  · subst q
    obtain ⟨c,Hc,Hd⟩:=encode_allowed Hallowed
    have Hc':fromId id h=some c:=by
      by_cases he:id=0
      · simpa [he,fromId] using Hc
      · have hh:face h.val=h:=Fin.ext (Nat.mod_eq_of_lt h.isLt)
        simpa [he,hh] using Hc
    have Hrd:(Game.write s p.val id h.val).cells[p.val]! =
      ⟨id,if id=0 then 0 else h.val⟩:=by simp [HyperbolicBugma.WriteFrame.write_read hp]
    rw [Hrd]
    change decodeEntity (get (writeCell t p ((fromId id h).getD empty)) p)=_
    rw [get_writeCell_same,Hc'];exact Hd
  · have hneq:p.val≠q.val:=fun he=>hq (Fin.ext he.symm)
    rw [HyperbolicBugma.WriteFrame.write_outside hb hneq]
    change decodeEntity (get (writeCell t p ((fromId id h).getD empty)) q)=_
    rw [get_writeCell_other t (Ne.symm hq)];exact H.read q

theorem state_clear {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t) (q:Fin n) :
    Rel (Game.clear s q.val) (FullState.clear t q) :=
  state_write H q 0 0 (by simp [allowedEntity])

end HyperbolicBugma.RestrictedStateRel
