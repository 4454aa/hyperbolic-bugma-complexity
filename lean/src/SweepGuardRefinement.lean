import DirectionalReadAudit
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame

theorem entryReadD_Qrefine {D : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g : Geometry} {p port h d k : Nat}
    {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)} {r : CarryAcc}
    (hm : d≠2→Q p port h (k+1)=true→Q' p port h (k+1)=true)
    (hc : entryReadD D Q R g p port h d k stack targets r=true) :
    entryReadD D Q' R g p port h d k stack targets r=true := by
  unfold entryReadD at hc ⊢
  cases ht : targets[k]? with
  | none=>trivial
  | some v=>
    rcases v with ⟨b,bh⟩
    simp only [ht,Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1,?_⟩
    by_cases hg : carryGuard r (stack[k]?.getD default).fst (stack[k]?.getD default).snd.fst (stack[k]?.getD default).snd.snd
    · simp [hg]
    · simp only [hg,if_false] at hc ⊢
      by_cases hd : d=2
      · simpa [hd] using hc.2
      · have hdb : (d==2)=false := by simpa using hd
        simp only [hdb,Bool.false_eq_true,if_false,Bool.and_eq_true] at hc ⊢
        exact ⟨hm hd hc.2.1,hc.2.2⟩

theorem carryReadD_Qrefine {D : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g : Geometry} {p port h d : Nat}
    {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)} {ks : List Nat} {r : CarryAcc}
    (hm : ∀ k,d≠2→Q p port h (k+1)=true→Q' p port h (k+1)=true)
    (hc : carryReadD D Q R g p port h d stack targets ks r=true) :
    carryReadD D Q' R g p port h d stack targets ks r=true := by
  induction ks generalizing r with
  | nil=>trivial
  | cons k ks ih=>
    simp only [carryReadD,Bool.and_eq_true] at hc ⊢
    refine ⟨entryReadD_Qrefine (hm k) hc.1,?_⟩
    cases hs : carryEntry g p port h d stack targets k r with
    | error e=>simp [hs] at hc
    | ok z=>cases z with
      | done u=>trivial
      | yield u=>exact ih (by simpa [hs] using hc.2)

theorem tailReadD_Qrefine {D : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g : Geometry} {p h q td d : Nat}
    {stack : List (Nat×Nat×Nat)} {s : State}
    (hm : ∀ k,d≠0→d≠2→Q p ((h+d)%4) h (k+1)=true→Q' p ((h+d)%4) h (k+1)=true)
    (hc : tailReadD D Q R g p h q td d stack s=true) :
    tailReadD D Q' R g p h q td d stack s=true := by
  unfold tailReadD at hc ⊢
  by_cases hen : enemy s.cells[q]!.id=true
  · simpa [hen] using hc
  · simp only [hen,if_false] at hc ⊢
    by_cases hz : s.cells[q]!.id==0
    · simp only [hz,if_true] at hc ⊢
      by_cases hd : d=0
      · simpa [hd] using hc
      · have hdb : (d==0)=false := by simpa using hd
        simp only [hdb,Bool.false_eq_true,if_false,Bool.and_eq_true] at hc ⊢
        exact ⟨⟨hc.1.1,carryReadD_Qrefine (fun k=>hm k hd) hc.1.2⟩,hc.2⟩
    · simp [hz]

/-- Strengthening geometric sweep masks by the actual player origin,
side-action parity and known open advance does not invalidate any
previous directional audit. -/
def actionSweepGuard (R : Nat→Bool) (g : Geometry) (Q : Nat→Nat→Nat→Nat→Bool)
    (p port h k : Nat) : Bool :=
  R p && decide (port<4 ∧ h<4 ∧ (port+h)%2=1) && (step g p port).isSome && Q p port h k

theorem actionReadsD_guardedQ {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {s : State} {d : Nat}
    (hc : actionReadsD D Q R g s d=true) :
    actionReadsD D (actionSweepGuard R g Q) R g s d=true := by
  unfold actionReadsD at hc ⊢
  by_cases hactive : (s.status != 0 || decide (d≥4))=true
  · simp [hactive]
  · have hfalse : (s.status != 0 || decide (d≥4))=false := by cases h : (s.status != 0 || decide (d≥4)) <;> simp_all
    simp only [hfalse,Bool.false_eq_true,if_false,Bool.and_eq_true] at hc ⊢
    refine ⟨hc.1,?_⟩
    have hh0 := hc.1.1
    simp only [directionTopScanCheck,Bool.and_eq_true,canonical,decide_eq_true_eq] at hh0
    have hp:=hh0.1.1
    have hh:=hh0.1.2.1
    have hd : d<4 := by simp at hactive; omega
    cases hs : step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>trivial
    | some v=>
      rcases v with ⟨q,td⟩
      simp only [hs,Bool.and_eq_true] at hc ⊢
      refine ⟨hc.2.1,?_⟩
      cases ha : beginPush g s q td with
      | none=>trivial
      | some t=>
        simp only [ha] at hc ⊢
        apply tailReadD_Qrefine ?_ hc.2.2
        intro k hd0 hd2 hq
        have ho : (((s.cells[s.player]!.h+d)%4)+s.cells[s.player]!.h)%2=1 := by omega
        simp [actionSweepGuard,hp,hh,ho,hs,hq]; omega
end HyperbolicBugma.ReadAudit
