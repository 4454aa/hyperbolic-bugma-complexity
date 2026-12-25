import RestrictedTransition
namespace HyperbolicBugma.RestrictedContinue
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep
open HyperbolicBugma.RestrictedEvents HyperbolicBugma.RestrictedFollow HyperbolicBugma.RestrictedFinish
open HyperbolicBugma.RestrictedTransition

def oldContinue (g:Game.Geometry) (p port h d:Nat) (stack:List (Nat×Nat×Nat))
    (q td:Nat) (s:Game.State) : Except String (Option Game.State) := do
  if Game.enemy s.cells[q]!.id then
    let id:=s.cells[q]!.id
    let s:=Game.damage g s q
    let s:=if id==11 then Game.damage g s p else s
    return some (Game.finish g s)
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let s:={Game.write (Game.clear s p) q 1 nh with player:=q}
    if d==0 then return some (Game.finish g s)
    else
      let targets:=Game.ray g q nh
      let r←TransitionFrame.carryLoop g p port h d stack targets (List.range' 0 stack.length) ⟨[],s⟩
      return some (Game.finish g r.2)
  else return none

def fullContinue {n:Nat} (g:FullRules.Geometry n) (p:Fin n) (port h d:Facing)
    (stack:List (FullRules.HeartEntry n)) (q:Fin n) (td:Facing) (s:FullState.State n) : Option (FullState.State n) := do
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

set_option maxHeartbeats 50000 in
theorem continue_exact {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t) (Hgood:goodState g.rows.size s)
    (p q:Fin g.rows.size) (port h d td:Facing)
    (Hp:s.player=p.val)
    (stack:List (FullRules.HeartEntry g.rows.size))
    (Hstack:∀ x∈stack,Game.heart x.2.2=true)
    {X:Option Game.State}
    (HX:oldContinue g p.val port.val h.val d.val (stack.map forgetHeart) q.val td.val s=.ok X) :
    MoveRel X (fullContinue (adaptGeometry g) p port h d stack q td t) := by
  unfold oldContinue at HX
  unfold fullContinue
  have He:=enemy_eq (Hgood.2.2.2 q.val q.isLt)
  rw [RestrictedStateRel.id_eq H q,He]
  by_cases Hen:Game.enemy s.cells[q.val]!.id=true
  · simp only [Hen,if_true] at HX ⊢
    have Hd:=combat_exact Hg H Hgood q d Hen
    have Hf:=finish_exact Hg Hd.1 Hd.2
    simp only [←Hp] at HX
    have Hx:=Except.ok.inj HX
    rw [←Hx]
    exact MoveRel.some Hf.1 Hf.2
  · simp only [Hen,Bool.false_eq_true,if_false] at HX ⊢
    by_cases hz:s.cells[q.val]!.id=0
    · simp only [hz,BEq.beq,decide_true,if_true] at HX ⊢
      let nh:=face (td.val+4-d.val)
      have Ha:allowedEntity ⟨1,if (1:Nat)=0 then 0 else nh.val⟩:=allowed_write (Or.inr (Or.inl rfl))
      let s' : Game.State:={Game.write (Game.clear s p.val) q.val 1 nh.val with player:=q.val}
      let t' : FullState.State g.rows.size:={writeId (clear t p) q 1 nh with player:=q}
      have Hw:Rel s' t':=state_player_change (state_write (state_clear H p) q 1 nh Ha) q
      have Gw:goodState g.rows.size s':=good_player (good_write (good_clear Hgood p) q 1 nh Ha) q
      by_cases hd:d=0
      · simp only [hd,BEq.beq,decide_true,if_true] at HX ⊢
        have Hx:=Except.ok.inj HX
        rw [←Hx]
        have Hf:=finish_exact Hg Hw Gw
        simpa only [s',t',nh,hd,face,Fin.val_zero,Nat.sub_zero,Nat.add_mod_right] using MoveRel.some Hf.1 Hf.2
      · have hdv:d.val≠0:=fun he=>hd (Fin.ext he)
        simp [hd,hdv,bind,Except.bind,Pure.pure,Except.pure] at HX ⊢
        have htargets:=ray_exact Hg g.rows.size q nh
        change (FullRules.ray (adaptGeometry g) q nh).map forgetPose=Game.ray g q ((td.val+4-d.val)%4) at htargets
        rw [←htargets] at HX
        let u:TransitionFrame.CarryAcc:=⟨[],s'⟩
        let v:FollowEquiv.RawAcc g.rows.size:=⟨[],t'⟩
        have Hc:CarryRel u v:=⟨rfl,Hw,Gw⟩
        have hu:u=⟨[],{Game.write (Game.clear s p.val) q.val 1 ((td.val+4-d.val)%4) with player:=q.val}⟩:=rfl
        rw [←hu] at HX
        cases he:TransitionFrame.carryLoop g p.val port.val h.val d.val (stack.map forgetHeart)
            ((FullRules.ray (adaptGeometry g) q nh).map forgetPose) (List.range' 0 stack.length) u with
        | error e=>rw [he] at HX; cases HX
        | ok r=>
          rw [he] at HX
          have hX : X=some (Game.finish g r.2):=(Except.ok.inj HX).symm
          obtain ⟨Y,hY,hrel⟩:=carryRange_exact Hg Hs Hc p port h d stack (FullRules.ray (adaptGeometry g) q nh) Hstack (by simpa only [List.length_map] using he)
          rw [hX]
          simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero,
            Nat.add_sub_cancel,Nat.div_one] at hY
          have hv:v=⟨[],{writeId (clear t p) q 1 (face (td.val+4-d.val)) with player:=q}⟩:=rfl
          rw [←hv]
          change MoveRel (some (Game.finish g r.2))
            ((forIn (m:=Option) (List.range' 0 stack.length) v (FollowEquiv.rawEntry (adaptGeometry g)
              stack (FullRules.ray (adaptGeometry g) q nh) p port h d)).bind (fun y=>some (FullRules.finish (adaptGeometry g) y.2)))
          rw [hY]
          exact MoveRel.some (finish_exact Hg hrel.state hrel.good).1 (finish_exact Hg hrel.state hrel.good).2
    · simp [hz] at HX ⊢
      change Except.ok none=Except.ok X at HX
      cases HX
      exact MoveRel.none

end HyperbolicBugma.RestrictedContinue
