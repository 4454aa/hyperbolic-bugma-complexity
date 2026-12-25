import GuardedCarryEntryLocal
import GuardedCarryLoop
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame HyperbolicBugma.ScanFrame

def entrySweepMatch (f : Nat→Nat) (g g' : Geometry) (p p' port port' h h' d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (k : Nat) (r : CarryAcc) : Prop :=
  let a:=(stack[k]?.getD default).fst
  let ah:=(stack[k]?.getD default).snd.fst
  let id:=(stack[k]?.getD default).snd.snd
  ∀ b bh,targets[k]?=some (b,bh) → ¬carryGuard r a ah id → d≠2 →
    g'.sweep p' port' h' (k+1)=(g.sweep p port h (k+1)).map (List.map (mapEvent f (fun _=>0)))

/-- The sweep table is queried only for actual lateral carrier iterations.
    The unused tail of the carrier stack, and every axial move, impose
    no sweep-table equality. -/
def sweepReadMatch (f : Nat→Nat) (g g' : Geometry) (p p' port port' h h' d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) :
    List Nat→CarryAcc→Prop
  | [],_=>True
  | k::ks,r=>entrySweepMatch f g g' p p' port port' h h' d stack targets k r ∧
    ∀ u,carryEntry g p port h d stack targets k r=.ok (.yield u) →
      sweepReadMatch f g g' p p' port port' h h' d stack targets ks u

theorem sweepReadMatch_of_all {f : Nat→Nat} {g g' : Geometry}
    {p p' port port' h h' d : Nat} {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)}
    {ks : List Nat} {r : CarryAcc}
    (hs : ∀ k∈ks,d≠2→g'.sweep p' port' h' (k+1)=(g.sweep p port h (k+1)).map (List.map (mapEvent f (fun _=>0)))) :
    sweepReadMatch f g g' p p' port port' h h' d stack targets ks r := by
  induction ks generalizing r with
  | nil=>trivial
  | cons k ks ih=>
    refine ⟨?_,?_⟩
    · intro b bh hb hg hd
      exact hs k (by simp) hd
    · intro u hu
      exact ih (fun j hj=>hs j (by simp [hj]))

theorem carryLocal_consumed {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    {p p' port port' h h' d : Nat} {stack : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {ks : List Nat} {r u : CarryAcc}
    (hf : ∀ x y,f x=f y→x=y)
    (hstep : StepMatch (fun q=>R q=true) f g g') (hsz : g.rows.size≤g'.rows.size)
    (hm : carryAccRel (fun q=>R q=true) f (fun _=>0) r u)
    (hk : ∀ k∈ks,k<stack.length)
    (hstack : ∀ z∈stack,z.2.1<4 ∧ z.2.2≠0)
    (htarg : ∀ k∈ks,targets'[k]?=(targets[k]?).map (fun (b,bh)=>(f b,heading (fun _=>0) b bh)))
    (hsweep : sweepReadMatch f g g' p p' port port' h h' d stack targets ks r)
    (hc : carryReadStrong R g p port h d stack targets ks r=true) :
    CarryLocal (fun q=>R q=true) f (fun _=>0)
      (carryEntry g p port h d stack targets)
      (carryEntry g' p' port' h' d (relabelHearts f (heading (fun _=>0)) stack) targets') ks r u := by
  induction ks generalizing r u with
  | nil=>trivial
  | cons k ks ih =>
    have hki:=hk k (by simp)
    generalize he : stack[k] = z
    rcases z with ⟨a,ah,id⟩
    have hget : stack[k]?=some (a,ah,id) := by rw [List.getElem?_eq_getElem hki,he]
    have hz:=hstack (a,ah,id) (List.mem_of_getElem? hget)
    have hget' : (relabelHearts f (heading (fun _=>0)) stack)[k]?=some (f a,heading (fun _=>0) a ah,id) := by
      rw [relabelHearts,List.getElem?_map,hget]
      rfl
    simp only [carryReadStrong,Bool.and_eq_true] at hc
    have hs := hsweep.1
    simp only [entrySweepMatch,hget,Option.getD_some] at hs
    have hentry:=entry_checked_local_sweep hf hm hstep hsz hz.1 hz.2 hget hget'
      (by simp [relabelHearts]) (htarg k (by simp)) hs hc.1
    refine ⟨hentry,?_⟩
    intro r' u' he he'
    have hrel : carryAccRel (fun q=>R q=true) f (fun _=>0) r' u' := by
      simpa [he,he',carryStepRel] using hentry
    have hrec : carryReadStrong R g p port h d stack targets ks r'=true := by simpa [he] using hc.2
    exact ih hrel (fun j hj=>hk j (by simp [hj])) (fun j hj=>htarg j (by simp [hj]))
      (hsweep.2 r' he) hrec

end HyperbolicBugma.ReadAudit
