import RawGaugeTransition
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.RestrictedEncoding HyperbolicBugma.PushFrame
theorem good_gauge {n:Nat} {off:Nat→Nat} {s t:State}
    (hs:goodState n s) (ht:t.cells.size=n)
    (H:related (fun p=>p<n) id off s t) : goodState n t := by
  refine ⟨ht,?_,?_,?_⟩
  · simpa [H.2.1] using hs.2.1
  · rw [H.2.2];exact hs.2.2.1
  · intro p hp
    have he:t.cells[p]! =mapEntity off p s.cells[p]! := (H.1 p hp).2.2
    rw [he]
    have ha:=hs.2.2.2 p hp
    refine ⟨ha.1,?_,?_⟩
    · unfold mapEntity
      dsimp only
      split
      · decide
      · exact Nat.mod_lt _ (by decide)
    · intro H
      change s.cells[p]!.id=0 at H
      simp [mapEntity,H]

end HyperbolicBugma.RawGauge

namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
theorem transition_global_success {n:Nat} {off:Nat→Nat} {g g':Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t:State} (H:Rel n off s t)
    (hlive:s.status=0→s.cells[s.player]!.id≠0) {d:Nat} {u:State}
    (he:transition g s d=.ok (some u)) :
    ∃ v, transition g' t d=.ok (some v) ∧ Rel n off u v := by
  have HS:=transition_global_strong G SW HR H hlive d
  rw [he] at HS
  cases hb:transition g' t d with
  | error e=>rw [hb] at HS;contradiction
  | ok b=>
    rw [hb] at HS
    cases b with
    | none=>contradiction
    | some v=>exact ⟨v,rfl,HS⟩

theorem transition_global_refusal {n:Nat} {off:Nat→Nat} {g g':Geometry}
    (G:GeometryMatch n off g g') (SW:SweepMatch n off g g') (HR:Reciprocal n g)
    {s t:State} (H:Rel n off s t)
    (hlive:s.status=0→s.cells[s.player]!.id≠0) {d:Nat}
    (he:transition g s d=.ok none) : transition g' t d=.ok none := by
  have HS:=transition_global_strong G SW HR H hlive d
  rw [he] at HS
  cases hb:transition g' t d with
  | error e=>rw [hb] at HS;contradiction
  | ok b=>
    rw [hb] at HS
    cases b with
    | none=>rfl
    | some v=>contradiction
end HyperbolicBugma.RawGauge
