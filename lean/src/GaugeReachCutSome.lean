import GaugeReachCut
namespace HyperbolicBugma.FrameRuns
open HyperbolicBugma.Game HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.ReadAudit HyperbolicBugma.DamageFrame

/-- A genuine non-root state has passed a checked finishing action.
No special proof about the initial player's cell is needed to compare
cut predicates: at the distinguished none vertex both are false. -/
theorem sourceRun_some_playerRegion {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g : Geometry} {root s : State} {rev : Bool} {cut : State→Bool} {n : Nat}
    (ha : CertifiedActions D Q R g root rev cut) (hroot : sourceLive R root)
    (hr : Run g root rev cut (some s) n) : R s.player=true := by
  cases hr with
  | snoc hrun hcu hd hskip he ht=>
    obtain ⟨hread,_,hno⟩:=ha hrun hcu hd hskip
    exact step_playerRegion (sourceRun_live_certified ha hroot hrun).1 hd hread hno he ht

theorem certifiedReachCut_some {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {f off : Nat→Nat} {g : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool}
    (ha : CertifiedActions D Q R g root rev cut) (hroot : sourceLive R root)
    (hcut : ∀ s t,R s.player=true→related (fun q=>R q=true) f off s t→cut s=Cut t) :
    ReachCut g root rev cut Cut (moduleRel R f off Root) := by
  intro v V n hr h
  cases v with
  | none=>cases V with | none=>rfl | some t=>exact False.elim h
  | some s=>
    cases V with
    | none=>exact False.elim h
    | some t=>exact hcut s t (sourceRun_some_playerRegion ha hroot hr) h.1
end HyperbolicBugma.FrameRuns
