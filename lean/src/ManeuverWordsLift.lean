import ManeuverLift
namespace HyperbolicBugma.ManeuverWordsLift
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.CarrierProjection
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame
open HyperbolicBugma.ManeuverBall HyperbolicBugma.ManeuverLift
set_option maxRecDepth 10000
attribute [local irreducible] maneuverG center

theorem run_lift {g G:Geometry} {f off:Nat→Nat} (hf:∀ x y,f x=f y→x=y)
    {u v:Nat×Nat} {ds:List Nat}
    (H:poseRun g u ds=some v) (Hd:∀ d∈ds,d<4)
    (Hstep:∀ p d q h,step g p d=some (q,h)→step G (f p) (heading off p d)=some (f q,heading off q h))
    (Hsweep:∀ p h d q nh,poseStep g p h d=some (q,nh)→d%2=1→
      (eventsAt G.rows (f p) (heading off p ((h+d)%4)) (heading off p h)).map Event.cell=
        ((eventsAt g.rows p ((h+d)%4) h).map Event.cell).map (Option.map f)) :
    poseRun G (f u.1,heading off u.1 u.2) ds=some (f v.1,heading off v.1 v.2) := by
  induction ds generalizing u with
  | nil=>
    simp only [poseRun,Option.some.injEq] at H
    subst v;rfl
  | cons d ds ih=>
    unfold poseRun at H ⊢
    cases he:poseStep g u.1 u.2 d with
    | none=>simp [he] at H
    | some z=>
      have hd:=Hd d (List.mem_cons_self)
      have hm:=poseStep_lift_cells hf hd he Hstep (Hsweep _ _ _ _ _ he)
      rw [hm]
      have Hrest:poseRun g z ds=some v:=by simpa [he] using H
      exact ih Hrest (fun d hh=>Hd d (List.mem_cons.mpr (Or.inr hh)))

theorem orient_word_dirs (h k:Nat) : ∀ d∈orientWord h k,d<4 := by
  unfold orientWord
  split <;> simp <;> omega

theorem orient_global {G:Geometry} {f off:Nat→Nat} (hf:∀ x y,f x=f y→x=y)
    (Hstep:∀ p d q h,step maneuverG p d=some (q,h)→step G (f p) (heading off p d)=some (f q,heading off q h))
    (Hsweep:∀ p h d q nh,poseStep maneuverG p h d=some (q,nh)→d%2=1→
      (eventsAt G.rows (f p) (heading off p ((h+d)%4)) (heading off p h)).map Event.cell=
        ((eventsAt maneuverG.rows p ((h+d)%4) h).map Event.cell).map (Option.map f))
    {h k:Nat} (hh:h<4) (hk:k<4) :
    poseRun G (f center,heading off center h) (orientWord h k)=some (f center,heading off center k) :=
  run_lift hf (orientation_word hh hk) (orient_word_dirs h k) Hstep Hsweep

end HyperbolicBugma.ManeuverWordsLift
