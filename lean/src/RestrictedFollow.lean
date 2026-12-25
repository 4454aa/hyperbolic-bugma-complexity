import RestrictedEvents
import RestrictedSweep
import FollowLoopEquiv
import TransitionFrame
namespace HyperbolicBugma.RestrictedFollow
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep

structure CarryRel {n:Nat} (a:TransitionFrame.CarryAcc) (b:FollowEquiv.RawAcc n) : Prop where
  moved : a.1=b.1.map Fin.val
  state : Rel a.2 b.2
  good : goodState n a.2

inductive StepRel {n:Nat} : ForInStep TransitionFrame.CarryAcc→ForInStep (FollowEquiv.RawAcc n)→Prop where
  | done {a b} : CarryRel a b→StepRel (.done a) (.done b)
  | yield {a b} : CarryRel a b→StepRel (.yield a) (.yield b)

def fullComplete {n:Nat} (g:FullRules.Geometry n) (stack:List (FullRules.HeartEntry n))
    (k:Nat) (r:FollowEquiv.RawAcc n) (a b:Fin n) (bh:Facing) (id:Nat) (events:List (FullRules.Event n)) :
    Option (ForInStep (FollowEquiv.RawAcc n)) :=
  match FullRules.sweepApply g r.2 a b events with
  | none=>some (.done ⟨r.1,r.2⟩)
  | some (trial,pushed)=>
    let s:=clear (writeId trial b id bh) a
    if k+1<stack.length ∧ (FullRules.scan g s s.player).length<k+1 then
      some (.done ⟨r.1++pushed,s⟩)
    else some (.yield ⟨r.1++pushed,s⟩)

theorem complete_exact {g:Game.Geometry} (Hg:StepSafe g)
    {r:TransitionFrame.CarryAcc} {u:FollowEquiv.RawAcc g.rows.size} (H:CarryRel r u)
    (a b:Fin g.rows.size) (bh:Facing) (id:Nat)
    (Hid:Game.heart id=true)
    (es:List (FullRules.Event g.rows.size)) (k:Nat)
    (stack:List (FullRules.HeartEntry g.rows.size)) :
    ∃ x y,TransitionFrame.carryComplete g (stack.map forgetHeart) k r a.val b.val bh.val id (es.map forgetEvent)=.ok x ∧
      fullComplete (adaptGeometry g) stack k u a b bh id es=some y ∧ StepRel x y := by
  have Hr:=sweep_exact Hg H.state H.good a b es
  unfold TransitionFrame.carryComplete fullComplete
  generalize hA:Game.sweepApply g r.snd a.val b.val (es.map forgetEvent)=X at Hr ⊢
  generalize hB:FullRules.sweepApply (adaptGeometry g) u.snd a b es=Y at Hr ⊢
  cases Hr with
  | none=>exact ⟨_,_,rfl,rfl,StepRel.done H⟩
  | @some s t ms ns Hrel Hgood Hms=>
    have ha:=allowed_write (id:=id) (h:=bh) (Or.inr (Or.inr (Or.inl Hid)))
    have Hw:=state_clear (state_write Hrel b id bh ha) a
    have Gw:=good_clear (good_write Hgood b id bh ha) a
    have Hmove:CarryRel ⟨r.1++ms,Game.clear (Game.write s b.val id bh.val) a.val⟩
        ⟨u.1++ns,clear (writeId t b id bh) a⟩ := by
      refine ⟨?_,Hw,Gw⟩
      simp [H.moved,Hms]
    have hs:=scan_exact Hg Hw Gw (clear (writeId t b id bh) a).player
    have hlen:=congrArg List.length hs
    rw [List.length_map,←Hw.player] at hlen
    simp only [List.length_map,hlen]
    split
    · exact ⟨_,_,rfl,rfl,StepRel.done Hmove⟩
    · exact ⟨_,_,rfl,rfl,StepRel.yield Hmove⟩

end HyperbolicBugma.RestrictedFollow

namespace HyperbolicBugma.RestrictedFollow
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep
open HyperbolicBugma.RestrictedEvents

-- An axial event's port is derived by the same exact reciprocal step.
theorem axial_exact {g:Game.Geometry} (Hg:StepSafe g)
    (a b:Fin g.rows.size) (ah:Facing) {q hd:Nat}
    (Hstep:Game.step g a.val ((ah.val+2)%4)=some (q,hd)) :
    (FullRules.axialEvents (adaptGeometry g) a b ah).map forgetEvent=
      [⟨some a.val,none,0,0⟩,⟨some b.val,some hd,1,1⟩] := by
  have hs:=step_exact Hg a (face (ah.val+2))
  change ((adaptGeometry g).step a (face (ah.val+2))).map forgetPose=
    Game.step g a.val ((ah.val+2)%4) at hs
  rw [Hstep] at hs
  unfold FullRules.axialEvents
  cases ht:(adaptGeometry g).step a (face (ah.val+2)) with
  | none=>simp [ht] at hs
  | some z=>
    rcases z with ⟨r,h⟩
    have hhd:h.val=hd:=(Prod.mk.inj (Option.some.inj (by simpa [ht,forgetPose] using hs))).2
    simp [ht,forgetEvent,hhd]

theorem carryEntry_exact {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {r:TransitionFrame.CarryAcc} {u:FollowEquiv.RawAcc g.rows.size} (H:CarryRel r u)
    (p:Fin g.rows.size) (port h d:Facing)
    (stack:List (FullRules.HeartEntry g.rows.size)) (targets:List (Fin g.rows.size×Facing))
    (Hstack:∀ x∈stack,Game.heart x.2.2=true)
    (k:Nat) (hk:k<stack.length)
    {X:ForInStep TransitionFrame.CarryAcc}
    (Hentry:TransitionFrame.carryEntry g p.val port.val h.val d.val
        (stack.map forgetHeart) (targets.map forgetPose) k r=.ok X) :
    ∃ Y,FollowEquiv.rawEntry (adaptGeometry g) stack targets p port h d k u=some Y ∧ StepRel X Y := by
  have hs:∃ z,stack[k]?=some z:=⟨stack[k],List.getElem?_eq_getElem hk⟩
  obtain ⟨a,ha⟩:=hs
  rcases a with ⟨a,ah,id⟩
  have hmem:(a,ah,id)∈stack:=List.mem_of_getElem? ha
  have Hid:=Hstack _ hmem
  unfold TransitionFrame.carryEntry at Hentry
  unfold FollowEquiv.rawEntry
  simp only [ha,Option.map_some,List.getElem?_map,Option.getD_some,forgetHeart,Prod.fst,Prod.snd] at Hentry ⊢
  cases ht:targets[k]? with
  | none=>
    simp [ht,bind,Option.bind,Pure.pure] at Hentry
    subst X
    exact ⟨_,by simp [ht,bind,Option.bind,Pure.pure],StepRel.done H⟩
  | some z=>
    rcases z with ⟨b,bh⟩
    simp only [ht,Option.map_some,forgetPose,Prod.fst,Prod.snd] at Hentry ⊢
    simp only [Option.map,Option.getD,forgetHeart,forgetPose,Prod.fst,Prod.snd] at Hentry
    have Hm:a.val∈r.1↔a∈u.1:=by
      rw [H.moved,←List.contains_iff_mem,forget_contains,List.contains_iff_mem]
    have hi:=RestrictedStateRel.id_eq H.state a
    have hh:=heading_eq H.state a
    have Hheading : heading u.2 a=ah ↔ r.2.cells[a.val]!.h=ah.val :=
      ⟨fun he=>by rw [←hh,he],fun he=>Fin.ext (hh.trans he)⟩
    have Hbool : (u.1.contains a || idAt u.2 a != id || heading u.2 a != ah)=true ↔
        (a.val∈r.1∨r.2.cells[a.val]!.id≠id)∨r.2.cells[a.val]!.h≠ah.val := by
      simp only [Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,ne_eq,hi,Hheading,Hm]
    by_cases hb:(a.val∈r.1∨r.2.cells[a.val]!.id≠id)∨r.2.cells[a.val]!.h≠ah.val
    · have hb':(u.1.contains a || idAt u.2 a != id || heading u.2 a != ah)=true := Hbool.mpr hb
      rw [if_pos hb] at Hentry
      have HX:=Except.ok.inj Hentry
      subst X
      refine ⟨_,?_,StepRel.done H⟩
      rw [if_pos hb'];rfl
    · have hb' : (u.1.contains a || idAt u.2 a != id || heading u.2 a != ah)=false :=
        Bool.eq_false_iff.mpr (fun he=>hb (Hbool.mp he))
      rw [if_neg hb] at Hentry
      simp only [hb',Bool.false_eq_true,if_false,bind,Option.bind,Pure.pure]
      by_cases hd:d.val=2
      · have hd':d=2:=Fin.ext hd
        simp only [hd,if_true] at Hentry
        cases he:Game.step g a.val ((ah.val+2)%4) with
        | none=>simp [he] at Hentry
        | some z=>
          rcases z with ⟨q,hdq⟩
          simp only [he] at Hentry
          have Hax:=axial_exact Hg a b ah he
          have hc:=complete_exact Hg H a b bh id Hid (FullRules.axialEvents (adaptGeometry g) a b ah) k stack
          obtain ⟨A,B,HA,HB,Hr⟩:=hc
          rw [Hax] at HA
          have hX:=Except.ok.inj (Hentry.symm.trans HA)
          subst X
          refine ⟨B,?_,Hr⟩
          cases hs:FullRules.sweepApply (adaptGeometry g) u.snd a b (FullRules.axialEvents (adaptGeometry g) a b ah) <;>
            simpa [fullComplete,hd',hs] using HB
      · have hd':d≠2:=fun hh=>hd (congrArg Fin.val hh)
        simp only [if_neg hd] at Hentry
        cases he:g.sweep p.val port.val h.val (k+1) with
        | none=>simp [he] at Hentry
        | some es=>
          simp only [he] at Hentry
          have Hr:=sweep_roundtrip Hs p port h (k+1) he
          obtain ⟨A,B,HA,HB,Hr'⟩:=complete_exact Hg H a b bh id Hid ((adaptGeometry g).sweep p port h (k+1)) k stack
          rw [Hr] at HA
          have hX:=Except.ok.inj (Hentry.symm.trans HA)
          subst X
          refine ⟨B,?_,Hr'⟩
          cases hs:FullRules.sweepApply (adaptGeometry g) u.snd a b ((adaptGeometry g).sweep p port h (k+1)) <;>
            simpa [fullComplete,hd',hs] using HB

end HyperbolicBugma.RestrictedFollow

namespace HyperbolicBugma.RestrictedFollow
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma
open HyperbolicBugma.RestrictedPush HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedSweep HyperbolicBugma.RestrictedEvents

theorem carryLoop_exact {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {r:TransitionFrame.CarryAcc} {u:FollowEquiv.RawAcc g.rows.size} (H:CarryRel r u)
    (p:Fin g.rows.size) (port h d:Facing)
    (stack:List (FullRules.HeartEntry g.rows.size)) (targets:List (Fin g.rows.size×Facing))
    (Hstack:∀ x∈stack,Game.heart x.2.2=true)
    (ks:List Nat) (Hlen:∀ k∈ks,k<stack.length)
    {X:TransitionFrame.CarryAcc}
    (Hloop:TransitionFrame.carryLoop g p.val port.val h.val d.val
        (stack.map forgetHeart) (targets.map forgetPose) ks r=.ok X) :
    ∃ Y,forIn (m:=Option) ks u (FollowEquiv.rawEntry (adaptGeometry g) stack targets p port h d)=some Y ∧ CarryRel X Y := by
  induction ks generalizing r u X with
  | nil=>
    have Hx: r=X:=Except.ok.inj Hloop
    subst X
    exact ⟨u,rfl,H⟩
  | cons k ks ih=>
    unfold TransitionFrame.carryLoop at Hloop
    cases he:TransitionFrame.carryEntry g p.val port.val h.val d.val (stack.map forgetHeart) (targets.map forgetPose) k r with
    | error e=>simp [he,bind,Except.bind] at Hloop
    | ok z=>
      simp only [he,bind,Except.bind] at Hloop
      obtain ⟨v,hv,Hstep⟩:=carryEntry_exact Hg Hs H p port h d stack targets Hstack k (Hlen k (by simp)) he
      rw [List.forIn_cons,hv]
      cases Hstep with
      | done hr=>
        have hx:=Except.ok.inj Hloop
        subst X
        exact ⟨_,rfl,hr⟩
      | yield hr=>
        obtain ⟨Y,hY,hR⟩:=ih hr (fun k hk=>Hlen k (by simp [hk])) Hloop
        exact ⟨Y,hY,hR⟩

theorem carryRange_exact {g:Game.Geometry} (Hg:StepSafe g) (Hs:SweepSafe g)
    {r:TransitionFrame.CarryAcc} {u:FollowEquiv.RawAcc g.rows.size} (H:CarryRel r u)
    (p:Fin g.rows.size) (port h d:Facing)
    (stack:List (FullRules.HeartEntry g.rows.size)) (targets:List (Fin g.rows.size×Facing))
    (Hstack:∀ x∈stack,Game.heart x.2.2=true)
    {X:TransitionFrame.CarryAcc}
    (Hloop:TransitionFrame.carryLoop g p.val port.val h.val d.val
        (stack.map forgetHeart) (targets.map forgetPose) (List.range' 0 (stack.map forgetHeart).length) r=.ok X) :
    ∃ Y,forIn (m:=Option) [:stack.length] u (FollowEquiv.rawEntry (adaptGeometry g) stack targets p port h d)=some Y ∧ CarryRel X Y := by
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  simp only [List.length_map] at Hloop
  exact carryLoop_exact Hg Hs H p port h d stack targets Hstack _ (fun k hk=>by simpa [List.mem_range'] using hk) Hloop

end HyperbolicBugma.RestrictedFollow
