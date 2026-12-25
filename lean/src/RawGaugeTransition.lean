import RawGaugeCarry
import RawGaugeAxial
import TransitionBridge
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def StepResultRel (n:Nat) (off:Nat→Nat) : Except String (Option State)→Except String (Option State)→Prop
  | .error _,_=>True
  | .ok none,.ok none=>True
  | .ok (some s),.ok (some t)=>Rel n off s t
  | _,_=>False

def InitialPushRel (n:Nat) (off:Nat→Nat) : Option State→Option State→Prop
  | none,none=>True
  | some s,some t=>Rel n off s t
  | _,_=>False

theorem beginPush_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {s t:State} (H:Rel n off s t) {q td:Nat} (hq:q<n) (htd:td<4) :
    InitialPushRel n off (beginPush g s q td) (beginPush g' t q (heading off q td)) := by
  have hid:t.cells[q]!.id=s.cells[q]!.id:=related_id H.2.2 hq
  unfold beginPush
  rw [hid]
  by_cases he:heart s.cells[q]!.id=true
  · simp only [he,if_true,push_global H G none hq htd]
    cases hs:pushPlan g s q td with
    | none=>trivial
    | some ms=>exact commit_global H (push_valid G none hq htd hs)
  · simp only [he,if_false]
    exact H

theorem carry_finish_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {a b:Except String CarryAcc} (H:CarryResultRel n off a b) :
    StepResultRel n off ((fun x=>some (finish g x.snd)) <$> a) ((fun x=>some (finish g' x.snd)) <$> b) := by
  cases a with
  | error e=>trivial
  | ok r=>
    cases b with
    | error e=>exact False.elim H
    | ok u=>exact finish_global H.1 G

theorem tail_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {old s t:State} (HC:Canon n old) (H:Rel n off s t)
    {q td d:Nat} (hd:d<4) (he:step g old.player ((old.cells[old.player]!.h+d)%4)=some (q,td)) :
    StepResultRel n off
      (afterPush g old.player old.cells[old.player]!.h q td d (scan g old old.player) s)
      (afterPush g' old.player (heading off old.player old.cells[old.player]!.h) q (heading off q td) d
        (relabelHearts id (heading off) (scan g old old.player)) t) := by
  let p:=old.player
  let h:=old.cells[p]!.h
  let stack:=scan g old p
  have hp:p<n:=HC.2.1
  have hh:h<4:=(of_decide_eq_true (HC.2.2 p hp)).1
  have hQ:=G.2.2.1 p hp ((h+d)%4) (by omega) q td he
  have hq:q<n:=hQ.1
  have ht:td<4:=hQ.2
  have hid:t.cells[q]!.id=s.cells[q]!.id:=related_id H.2.2 hq
  change StepResultRel n off (afterPush g p h q td d stack s)
    (afterPush g' p (heading off p h) q (heading off q td) d (relabelHearts id (heading off) stack) t)
  have hnh:(heading off q td+4-d)%4=heading off q ((td+4-d)%4):=by unfold heading;omega
  unfold afterPush
  rw [hid]
  by_cases hen:enemy s.cells[q]!.id=true
  · simp only [hen,if_true]
    have H':=damage_global H G hq
    by_cases hc:s.cells[q]!.id=11
    · simp [hc,Pure.pure,Except.pure,StepResultRel]
      exact finish_global (damage_global H' G hp) G
    · simp [hc,Pure.pure,Except.pure,StepResultRel]
      exact finish_global H' G
  · simp only [hen,if_false]
    by_cases hz:s.cells[q]!.id=0
    · simp only [hz,beq_self_eq_true,if_true,hnh]
      let nh:=(td+4-d)%4
      let s':={write (clear s p) q 1 nh with player:=q}
      let t':={write (clear t p) q 1 (heading off q nh) with player:=q}
      have hn:Rel n off s' t':=rel_player (rel_write (rel_clear H hp) (id:=1) hq (by dsimp [nh];omega)) hq
      by_cases hd0:d=0
      · simp [hd0,Pure.pure,Except.pure,StepResultRel]
        simpa [s',t',nh,hd0] using finish_global hn G
      · simp only [hd0,beq_iff_eq,if_false,relabelHearts,List.length_map]
        let targets:=ray g q nh
        let targets':=ray g' q (heading off q nh)
        let stack':=relabelHearts id (heading off) stack
        have htargets:targets'=targets.map (fun (b,bh)=>(b,heading off b bh)):=by
          unfold targets targets' ray
          rw [G.1,G.2.1]
          exact rayAux_global G n hq (by dsimp [nh];omega)
        have hvalid:∀ a∈targets,a.1<n ∧ a.2<4:=rayAux_valid G _ hq (by dsimp [nh];omega)
        have hstack:∀ a∈stack,a.1<n ∧ a.2.1<4 ∧ heart a.2.2=true:=scan_valid G HC hp
        let ks:=List.range' 0 stack.length
        have hcarry:∀ k∈ks,∀ r u,CarryRel n off r u→
          CarryStepRel n off (carryEntry g p ((h+d)%4) h d stack targets k r)
            (carryEntry g' p ((heading off p h+d)%4) (heading off p h) d stack' targets' k u):=by
          intro k hk r u Hru
          have hki:k<stack.length:=by simpa [ks,List.mem_range'] using hk
          generalize helem:stack[k]=z
          rcases z with ⟨a,ah,c⟩
          have hget:stack[k]?=some (a,ah,c):=by rw [List.getElem?_eq_getElem hki,helem]
          have hA:=hstack (a,ah,c) (List.mem_of_getElem? hget)
          have hnon:c≠0:=by intro Hc;simp [Hc,heart] at hA
          have hget':stack'[k]?=some (a,heading off a ah,c):=by unfold stack' relabelHearts;rw [List.getElem?_map,hget];rfl
          have htar:targets'[k]?=(targets[k]?).map (fun (b,bh)=>(b,heading off b bh)):=by rw [htargets,List.getElem?_map]
          have htv:∀ b bh,targets[k]?=some (b,bh)→b<n ∧ bh<4:=fun b bh he=>hvalid (b,bh) (List.mem_of_getElem? he)
          have hax:∀ b bh b' th,d=2→targets[k]?=some (b,bh)→step g a ((ah+2)%4)=some (b',th)→b'=b:=by
            intro b bh b' th hd2 hb hstep
            have hB:=htv b bh hb
            have hback:=axial_target_global G.1 HR hp hh ht (by simpa [hd2] using he) (s:=old)
              (show old.cells[p]!.h=h from rfl) hget (by simpa [targets,nh,hd2] using hb) hB.1 hB.2
            exact (Prod.mk.inj (Option.some.inj (hstep.symm.trans hback))).1
          rw [show (heading off p h+d)%4=heading off p ((h+d)%4) by unfold heading;omega]
          exact entry_global G SW Hru hp hh (by omega) hA.1 hA.2.1 hnon hget hget'
            (by simp [stack',relabelHearts]) htar htv hax
        have hinit:CarryRel n off ⟨[],s'⟩ ⟨[],t'⟩:=⟨hn,rfl⟩
        have hloop:=carryLoop_global hinit hcarry
        exact carry_finish_global G hloop
    · simp [hz,Pure.pure,Except.pure,StepResultRel]

theorem transition_global_strong {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (SW:SweepMatch n off g g') (HR:Reciprocal n g) {s t:State} (H:Rel n off s t)
    (hlive:s.status=0→s.cells[s.player]!.id≠0) (d:Nat) :
    StepResultRel n off (transition g s d) (transition g' t d) := by
  rw [transition_mod,transition_mod]
  unfold transitionMod
  have hpl:t.player=s.player:=H.2.2.2.1
  rw [hpl,H.2.2.2.2]
  by_cases hs:(s.status !=0 || decide (d≥4))=true
  · simp [hs,StepResultRel]
  · have hs':(s.status !=0 || decide (d≥4))=false:=by simpa using hs
    have hstatus:s.status=0:=by simpa [bne,beq_iff_eq] using (Bool.or_eq_false_iff.mp hs').1
    have hd:d<4:=by simpa using (Bool.or_eq_false_iff.mp hs').2
    simp only [hs',if_false]
    have hp:=H.1.2.1
    have hhead:t.cells[s.player]!.h=heading off s.player s.cells[s.player]!.h:=
      related_heading_nonempty H.2.2 hp (hlive hstatus)
    rw [hhead,show (heading off s.player s.cells[s.player]!.h+d)%4=heading off s.player ((s.cells[s.player]!.h+d)%4) by unfold heading;omega]
    rw [G.2.2.2 s.player hp ((s.cells[s.player]!.h+d)%4) (by omega),scan_global H G hp]
    cases he:step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>trivial
    | some z=>
      rcases z with ⟨q,td⟩
      have hQ:=G.2.2.1 s.player hp ((s.cells[s.player]!.h+d)%4) (by omega) q td he
      have hinit:=beginPush_global G H hQ.1 hQ.2
      simp only [Bool.false_eq_true,if_false]
      dsimp only [Option.map]
      cases h1:beginPush g s q td with
      | none=>
        cases h2:beginPush g' t q (heading off q td) with
        | none=>trivial
        | some b=>simp [h1,h2,InitialPushRel] at hinit
      | some a=>
        cases h2:beginPush g' t q (heading off q td) with
        | none=>simp [h1,h2,InitialPushRel] at hinit
        | some b=>
          have hab:Rel n off a b:=by simpa [h1,h2,InitialPushRel] using hinit
          exact tail_global G SW HR H.1 hab hd he

/-- Every defined source transition in the genuine rules commutes with a
    pointwise rotation of the local frames, including all settlement. -/
theorem transition_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (SW:SweepMatch n off g g') (HR:Reciprocal n g) {s t:State}
    (hs:RestrictedEncoding.goodState n s) (ht:RestrictedEncoding.goodState n t)
    (H:related (fun p=>p<n) id off s t)
    (hlive:s.status=0→s.cells[s.player]!.id≠0) {d:Nat} {out:Option State}
    (he:transition g s d=.ok out) :
    transitionResultRel (fun p=>p<n) id off (transition g s d) (transition g' t d) := by
  have HS:=transition_global_strong G SW HR (rel_init hs ht H) hlive d
  rw [he] at HS ⊢
  cases he':transition g' t d with
  | error e=>rw [he'] at HS; cases out <;> contradiction
  | ok b=>
    rw [he'] at HS
    cases out with
    | none=>cases b with
      | none=>trivial
      | some t=>contradiction
    | some s=>cases b with
      | none=>contradiction
      | some t=>exact HS.2.2

end HyperbolicBugma.RawGauge
