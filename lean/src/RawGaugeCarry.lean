import RawGaugeSweep
import CarryEntryFrame
import TransitionLocal
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame
set_option maxHeartbeats 2000000

def CarryRel (n:Nat) (off:Nat→Nat) (r u:CarryAcc) : Prop :=
  Rel n off r.snd u.snd ∧ u.fst=r.fst

def CarryStepRel (n:Nat) (off:Nat→Nat) :
    Except String (ForInStep CarryAcc)→Except String (ForInStep CarryAcc)→Prop
  | .error _,_=>True
  | .ok (.done r),.ok (.done u)=>CarryRel n off r u
  | .ok (.yield r),.ok (.yield u)=>CarryRel n off r u
  | _,_=>False

def CarryResultRel (n:Nat) (off:Nat→Nat) :
    Except String CarryAcc→Except String CarryAcc→Prop
  | .error _,_=>True
  | .ok r,.ok u=>CarryRel n off r u
  | _,_=>False

def SweepMatch (n:Nat) (off:Nat→Nat) (g g':Geometry) : Prop :=
  ∀ p<n,∀ h<4,∀ port<4,∀ k es,g.sweep p port h k=some es→
    g'.sweep p (heading off p port) (heading off p h) k=some (es.map (mapEvent id off)) ∧
    ∀ e∈es,EventValid n e

theorem complete_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {stack stack':List (Nat×Nat×Nat)} {a b bh c k:Nat} {r u:CarryAcc} {es:List Event}
    (hm:CarryRel n off r u) (ha:a<n) (hb:b<n) (hh:bh<4)
    (hlen:stack'.length=stack.length) (he:∀ e∈es,EventValid n e) :
    CarryStepRel n off (carryComplete g stack k r a b bh c es)
      (carryComplete g' stack' k u a b (heading off b bh) c (es.map (mapEvent id off))) := by
  have hs:=sweep_global G hm.1 (a:=a) hb he
  unfold carryComplete
  cases h1:sweepApply g r.snd a b es with
  | none=>
    cases h2:sweepApply g' u.snd a b (es.map (mapEvent id off)) with
    | none=>exact hm
    | some z=>simp [h1,h2,GroupRel] at hs
  | some z=>
    rcases z with ⟨s,ms⟩
    cases h2:sweepApply g' u.snd a b (es.map (mapEvent id off)) with
    | none=>simp [h1,h2,GroupRel] at hs
    | some z=>
      rcases z with ⟨t,ns⟩
      have Hnew:Rel n off s t ∧ ns=ms:=by simpa [h1,h2,GroupRel] using hs
      have hnew:=rel_clear (rel_write Hnew.1 (id:=c) hb hh) ha
      have hscan:=scan_global hnew G hnew.1.2.1
      have hlenScan:=congrArg List.length hscan
      have hpl:(clear (write t b c (heading off b bh)) a).player=(clear (write s b c bh) a).player:=hnew.2.2.2.1
      simp only [relabelHearts,List.length_map,id_eq] at hlenScan
      have hlenScan' : (scan g' (clear (write t b c (heading off b bh)) a) (clear (write t b c (heading off b bh)) a).player).length =
          (scan g (clear (write s b c bh) a) (clear (write s b c bh) a).player).length:=by
        rw [hpl];exact hlenScan
      simp only [hlen,hlenScan']
      have hout:CarryRel n off ⟨r.fst++ms,clear (write s b c bh) a⟩
          ⟨u.fst++ns,clear (write t b c (heading off b bh)) a⟩:=
        ⟨hnew,by simp [hm.2,Hnew.2]⟩
      split <;> exact hout

theorem axial_events_valid {n a b d:Nat} (ha:a<n) (hb:b<n) (hd:d<4) :
    ∀ e∈axialEvents a b d,EventValid n e := by
  intro e he
  simp [axialEvents] at he
  rcases he with rfl|rfl
  · simp [EventValid,ha]
  · simp [EventValid,hb,hd]

theorem entry_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (SW:SweepMatch n off g g') {p h port d k a ah c:Nat} {stack stack':List (Nat×Nat×Nat)}
    {targets targets':List (Nat×Nat)} {r u:CarryAcc}
    (hm:CarryRel n off r u) (hp:p<n) (hh:h<4) (hport:port<4)
    (ha:a<n) (hah:ah<4) (hid:c≠0)
    (hs:stack[k]?=some (a,ah,c))
    (hs':stack'[k]?=some (a,heading off a ah,c))
    (hlen:stack'.length=stack.length)
    (ht:targets'[k]?=(targets[k]?).map (fun (b,bh)=>(b,heading off b bh)))
    (htvalid:∀ b bh,targets[k]?=some (b,bh)→b<n ∧ bh<4)
    (hax:∀ b bh q td,d=2→targets[k]?=some (b,bh)→step g a ((ah+2)%4)=some (q,td)→q=b) :
    CarryStepRel n off (carryEntry g p port h d stack targets k r)
      (carryEntry g' p (heading off p port) (heading off p h) d stack' targets' k u) := by
  unfold carryEntry
  simp only [hs,hs',Option.getD_some,ht]
  cases ht0:targets[k]? with
  | none=>exact hm
  | some z=>
    rcases z with ⟨b,bh⟩
    have hB:=htvalid b bh ht0
    simp only [Option.map_some]
    change CarryStepRel n off (if carryGuard r a ah c then _ else _)
      (if carryGuard u a (heading off a ah) c then _ else _)
    have hcanon:r.snd.cells[a]!.h<4:=(of_decide_eq_true (hm.1.1.2.2 a ha)).1
    have hweak:carryAccRel (fun q=>q<n) id off r u:=⟨hm.1.2.2,by simp [hm.2]⟩
    have hguard:=carryGuard_match (f:=id) (fun _ _ h=>h) hweak ha hah hid hcanon
    change carryGuard u a (heading off a ah) c↔carryGuard r a ah c at hguard
    by_cases hg:carryGuard r a ah c
    · simp only [hg,hguard.mpr hg,if_true];exact hm
    · have hg':¬carryGuard u a (heading off a ah) c:=fun h=>hg (hguard.mp h)
      simp only [hg,hg',if_false]
      by_cases hd:d=2
      · simp only [hd,beq_self_eq_true,if_true]
        rw [show (heading off a ah+2)%4=heading off a ((ah+2)%4) by unfold heading;omega]
        rw [G.2.2.2 a ha ((ah+2)%4) (by omega)]
        cases hx:step g a ((ah+2)%4) with
        | none=>trivial
        | some v=>
          rcases v with ⟨q,td⟩
          have hqb:=hax b bh q td hd ht0 hx
          subst q
          have htd:td<4:=(G.2.2.1 a ha ((ah+2)%4) (by omega) b td hx).2
          change CarryStepRel n off (carryComplete g stack k r a b bh c (axialEvents a b td))
            (carryComplete g' stack' k u a b (heading off b bh) c (axialEvents a b (heading off b td)))
          rw [←show (axialEvents a b td).map (mapEvent id off)=axialEvents a b (heading off b td) by simpa using axial_events_map id off a b td]
          exact complete_global G hm ha hB.1 hB.2 hlen (axial_events_valid ha hB.1 htd)
      · simp only [hd,if_false]
        cases hx:g.sweep p port h (k+1) with
        | none=>trivial
        | some es=>
          have hS:=SW p hp h hh port hport (k+1) es hx
          rw [hS.1]
          exact complete_global G hm ha hB.1 hB.2 hlen hS.2

theorem carryLoop_global {n:Nat} {off:Nat→Nat} {g g':Geometry}
    {p p' port port' h h' d:Nat} {stack stack':List (Nat×Nat×Nat)}
    {targets targets':List (Nat×Nat)} {ks:List Nat} {r u:CarryAcc}
    (hm:CarryRel n off r u)
    (he:∀ k∈ks,∀ r u,CarryRel n off r u→
      CarryStepRel n off (carryEntry g p port h d stack targets k r)
        (carryEntry g' p' port' h' d stack' targets' k u)) :
    CarryResultRel n off (carryLoop g p port h d stack targets ks r)
      (carryLoop g' p' port' h' d stack' targets' ks u) := by
  induction ks generalizing r u with
  | nil=>exact hm
  | cons k ks ih=>
    have hk:=he k (by simp) r u hm
    simp only [carryLoop]
    cases h1:carryEntry g p port h d stack targets k r with
    | error e=>trivial
    | ok a=>
      cases h2:carryEntry g' p' port' h' d stack' targets' k u with
      | error e=>cases a <;> simp [h1,h2,CarryStepRel] at hk
      | ok b=>
        cases a with
        | done a=>
          cases b with
          | done b=>simpa [h1,h2,CarryStepRel,bind,Except.bind,Pure.pure,Except.pure,CarryResultRel] using hk
          | yield b=>simp [h1,h2,CarryStepRel] at hk
        | yield a=>
          cases b with
          | done b=>simp [h1,h2,CarryStepRel] at hk
          | yield b=>
            have hab:CarryRel n off a b:=by simpa [h1,h2,CarryStepRel] using hk
            exact ih hab (fun j hj=>he j (by simp [hj]))

end HyperbolicBugma.RawGauge
