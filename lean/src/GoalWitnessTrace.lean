import GoalWitnessLite
namespace HyperbolicBugma.GoalSpur
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.CrossingTransport HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.Game
attribute [local irreducible] windowOK localOutcome fastFrameStep A indexOf startFrame reverseFrame normalWinWord reverseWinWord normalPortWord reversePortWord
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
inductive RealTrace (ix : Index) : Frame→List Nat→Option Frame→Prop where
  | nil (F : Frame) : RealTrace ix F [] (some F)
  | win {F : Frame} {d : Nat} (hw : windowOK F=true) (ha : localOutcome ix F d=2) :
      RealTrace ix F [d] none
  | live {F Q : Frame} {d : Nat} {ds : List Nat} {out : Option Frame}
      (hw : windowOK F=true) (ha : localOutcome ix F d=1)
      (hstep : fastFrameStep ix F d=some Q) (tail : RealTrace ix Q ds out) :
      RealTrace ix F (d::ds) out

theorem followReal_sound {ix : Index} {F : Frame} {w : List Nat} {out : Option Frame}
    (h : followReal ix F w=.ok out) : RealTrace ix F w out := by
  induction w generalizing F with
  | nil=>simp only [followReal,Except.ok.injEq] at h
         rw [←h];exact RealTrace.nil F
  | cons d ds ih=>
    -- A one-step unfold, never normalize the chart evaluator.
    simp only [followReal] at h
    split at h
    · contradiction
    · rename_i hw
      have hw' : windowOK F=true := by cases he : windowOK F <;> simp_all
      split at h
      · rename_i h2
        have hc2 : localOutcome ix F d=2 := by simpa using h2
        cases ds with
        | nil=>simp only [List.isEmpty_nil,if_true,pure,Except.pure,bind,Except.bind,Except.ok.injEq] at h
               subst out
               exact RealTrace.win hw' hc2
        | cons a as=>simp only [List.isEmpty_cons,if_false,throw,MonadExceptOf.throw,bind,Except.bind] at h
                     contradiction
      · split at h
        · rename_i h1
          have hc1 : localOutcome ix F d=1 := by simpa using h1
          split at h
          · contradiction
          · rename_i Q ht
            exact .live hw' hc1 ht (ih h)
        · contradiction

theorem winWordCheck_sound {r : Except String (Option Frame)} (h : winWordCheck r=true) :
    r=.ok none := by
  cases r with
  | error e=>simp [winWordCheck] at h
  | ok z=>cases z <;> simp_all [winWordCheck]

theorem actual_normal_win : RealTrace (indexOf A.toArray) startFrame normalWinWord none := by
  apply followReal_sound
  apply winWordCheck_sound
  have h:=goal_words_verified
  simp only [goalWordsChecked,Bool.and_eq_true] at h
  exact h.1.1.1

theorem actual_reverse_win : RealTrace (indexOf A.toArray) reverseFrame reverseWinWord none := by
  apply followReal_sound
  apply winWordCheck_sound
  have h:=goal_words_verified
  simp only [goalWordsChecked,Bool.and_eq_true] at h
  exact h.1.1.2

theorem actual_goal_costs : normalWinWord.length=10 ∧ reverseWinWord.length=20 ∧
    normalPortWord.length=18 ∧ reversePortWord.length=18 := by unfold normalWinWord reverseWinWord normalPortWord reversePortWord; decide

end HyperbolicBugma.GoalSpur
