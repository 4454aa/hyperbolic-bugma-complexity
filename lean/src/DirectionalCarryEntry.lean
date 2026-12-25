import GuardedCarryEntry
import DirectionalCarryComplete
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.TransitionFrame
theorem entry_checkedD {D : Nat→Nat→Bool} {SweepQ : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat}
    {p p' port port' h h' d k a ah id : Nat} {stack stack' : List (Nat×Nat×Nat)}
    {targets targets' : List (Nat×Nat)} {r u : CarryAcc}
    (hf : ∀ x y,f x=f y→x=y)
    (hm : carryAccRel (fun q=>R q=true) f (fun _=>0) r u)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g') (hsz : g.rows.size≤g'.rows.size)
    (hah : ah<4) (hid : id≠0)
    (hs : stack[k]?=some (a,ah,id)) (hs' : stack'[k]?=some (f a,heading (fun _=>0) a ah,id))
    (hlen : stack'.length=stack.length)
    (ht : targets'[k]?=(targets[k]?).map (fun (b,bh)=>(f b,heading (fun _=>0) b bh)))
    (hsweep : SweepQ p port h (k+1)=true →
      g'.sweep p' port' h' (k+1)=(g.sweep p port h (k+1)).map (List.map (mapEvent f (fun _=>0))))
    (hc : entryReadD D SweepQ R g p port h d k stack targets r=true) :
    carryStepRel (fun q=>R q=true) f (fun _=>0) (carryEntry g p port h d stack targets k r)
      (carryEntry g' p' port' h' d stack' targets' k u) := by
  unfold carryEntry
  simp only [hs,hs',Option.getD_some,ht]
  cases ht0 : targets[k]? with
  | none=>exact hm
  | some z=>
    rcases z with ⟨b,bh⟩
    simp only [Option.map_some]
    change carryStepRel _ f _ (if carryGuard r a ah id then _ else _) (if carryGuard u (f a) (heading (fun _=>0) a ah) id then _ else _)
    simp only [entryReadD,ht0,hs,Option.getD_some,Bool.and_eq_true] at hc
    have ha:=hc.1.1
    have hcanon:=hc.1.2
    have hh : r.snd.cells[a]!.h<4 := (of_decide_eq_true hcanon).1
    have hguard := carryGuard_match hf hm ha hah hid hh
    by_cases hg : carryGuard r a ah id
    · simp only [hg,hguard.mpr hg,if_true]; exact hm
    · have hg' : ¬carryGuard u (f a) (heading (fun _=>0) a ah) id := fun h=>hg (hguard.mp h)
      simp only [hg,hg',if_false] at hc ⊢
      by_cases hd : d=2
      · simp only [hd,beq_self_eq_true,if_true,Bool.and_eq_true] at hc ⊢
        rw [show heading (fun _=>0) a ah=ah by simp [heading,Nat.mod_eq_of_lt hah]]
        rw [hstep a ((ah+2)%4) ha hc.2.1 (by omega)]
        cases hx : step g a ((ah+2)%4) with
        | none=>simp [hx] at hc
        | some v =>
          rcases v with ⟨q,td⟩
          simp only [hx] at hc
          simp only [Option.map_some]
          have htd:=step_heading_lt hx
          change carryStepRel _ f _ (carryComplete g stack k r a b bh id (axialEvents a b td))
            (carryComplete g' stack' k u (f a) (f b) (heading (fun _=>0) b bh) id (axialEvents (f a) (f b) td))
          have he : (axialEvents a b td).map (mapEvent f (fun _=>0))=axialEvents (f a) (f b) td := by
            rw [axial_events_map]
            simp [heading,Nat.mod_eq_of_lt htd]
          rw [← he]
          exact complete_checkedD hf hstep hsz hm hlen hc.2.2
      · have hdb : (d==2)=false := by simpa using hd
        simp only [hd,hdb,Bool.false_eq_true,if_false,Bool.and_eq_true] at hc ⊢
        rw [hsweep hc.2.1]
        cases hx : g.sweep p port h (k+1) with
        | none=>simp [hx] at hc
        | some es=>
          simp only [hx] at hc
          simp only [Option.map_some]
          exact complete_checkedD hf hstep hsz hm hlen hc.2.2


end HyperbolicBugma.ReadAudit
