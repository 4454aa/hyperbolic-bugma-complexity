import StockBoardCore
import RealFirstGoal
import GoalAttack

namespace HyperbolicBugma.BoardGoalFinish
open HyperbolicBugma.Game HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.GoalAttack
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments

/-- Exact one-action win at the end of the dedicated goal spur, for
arbitrary valid lock stocks. The original damage and settlement rules
are not abstracted. -/
theorem goal_finish {g : Geometry} {stock : Nat→Option Entity}
    {p h a ah e eh v vh d td : Nat}
    (G : StockGoal g stock e eh v vh) (hp0:stock p=none) (ha0:stock a=none)
    (C : Carrier g (StockBoardCore.make g.rows.size stock p h a ah) p h a ah)
    (hd:d<4) (hE:step g p ((h+d)%4)=some (e,td)) :
    ∃ t,Path (RawAction g) (StockBoardCore.make g.rows.size stock p h a ah) t 1 ∧ t.status=1 := by
  have he :=make_sentinel (p:=p) (a:=a) (h:=h) (ah:=ah) G hp0 ha0
  have hep:e≠p := by intro H;have H0:=G.enemyAt;rw [H,hp0] at H0;contradiction
  have hea:e≠a := by intro H;have H0:=G.enemyAt;rw [H,ha0] at H0;contradiction
  have hvp:v≠p := by intro H;have H0:=G.supportAt;rw [H,hp0] at H0;contradiction
  have hva:v≠a := by intro H;have H0:=G.supportAt;rw [H,ha0] at H0;contradiction
  let t := {attackedState (StockBoardCore.make g.rows.size stock p h a ah) e v a ah with status:=1}
  have hwin :=goal_attack_win C he hd hE hep hvp hea hva
  exact ⟨t,Path.cons ⟨d,hd,hwin⟩ (Path.nil t),rfl⟩

end HyperbolicBugma.BoardGoalFinish
