import FollowLoopEquiv
namespace HyperbolicBugma.FollowEquiv
open HyperbolicBugma.FullState HyperbolicBugma.FullRules HyperbolicBugma.FollowScratch
/-- A state-space implementation with the heart-loop factored for direct
resource analysis. The following theorem relates it to the original rule. -/
def transitionFactored {n : Nat} (g : Geometry n) (old : State n) (d : Facing) : Option (State n) := do
  if old.terminal != 0 then none else do
    let p := old.player
    let h := heading old p
    let port := face (h.val+d.val)
    let (q,td) ← g.step p port
    let stack := scan g old p
    let mut s := old
    if heart (idAt s q) then
      let moves ← pushPlan g s q td
      s := commitPush s moves
    if enemy (idAt s q) then s := combat g s q d
    else if idAt s q==0 then
      let nh := face (td.val+4-d.val)
      s := {writeId (clear s p) q 1 nh with player:=q}
      if d != 0 then
        let targets := ray g q nh
        s ← oldFollow g stack targets p port h d s
    else none
    if let some theme := g.floor s.player then s := {s with theme:=theme}
    return finish g s

theorem transitionFactored_eq {n : Nat} (g : Geometry n) (s : State n) (d : Facing) :
    transition g s d=transitionFactored g s d := by
  unfold transition transitionFactored oldFollow
  simp [bind,Pure.pure,Option.bind_assoc]
  congr 5
  all_goals try rfl

end HyperbolicBugma.FollowEquiv
