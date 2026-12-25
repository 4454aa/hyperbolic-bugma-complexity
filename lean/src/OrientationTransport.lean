import ManeuverPrefix
import WideRouteLift
namespace HyperbolicBugma.OrientationTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.BoardTransport HyperbolicBugma.RemoteSettlement HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.ManeuverBall HyperbolicBugma.ManeuverPrefix
open HyperbolicBugma.GaugeManeuverChart HyperbolicBugma.GaugeManeuverSweep HyperbolicBugma.ManeuverWordsLift
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.PushFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
attribute [local irreducible] ball3 center

theorem poseRun_transport {ts:Array Frame} {stock:Nat→Option Entity} {e eh v vh:Nat}
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one)
    (L:StepLaws (fullG ts)) (Hw:WellStock stock) (Hgoal:StockGoal (fullG ts) stock e eh v vh)
    {u z:Nat×Nat} {ds:List Nat} (H:poseRun (fullG ts) u ds=some z)
    (Hdirs:∀ d∈ds,d<4)
    (Hclear:∀ pre post,pre++post=ds→∀ q h,
      poseRun (fullG ts) u pre=some (q,h)→∀ j,InBall ts q j→Vacant (fullG ts) stock e v j)
    {a ah:Nat}
    (C:Carrier (fullG ts) (make (fullG ts).rows.size stock u.1 u.2 a ah) u.1 u.2 a ah)
    (Hfree:stock u.1=none∧stock a=none) :
    ∃ b bh,Segments.Path (RawAction (fullG ts))
      (make (fullG ts).rows.size stock u.1 u.2 a ah)
      (make (fullG ts).rows.size stock z.1 z.2 b bh) ds.length ∧
      Carrier (fullG ts) (make (fullG ts).rows.size stock z.1 z.2 b bh) z.1 z.2 b bh ∧ stock z.1=none∧stock b=none := by
  induction ds generalizing u a ah with
  | nil=>
    simp only [poseRun,Option.some.injEq] at H
    subst z
    exact ⟨a,ah,.nil _,C,Hfree⟩
  | cons d ds ih=>
    unfold poseRun at H
    cases he:poseStep (fullG ts) u.1 u.2 d with
    | none=>simp [he] at H
    | some x=>
      rcases x with ⟨q,j⟩
      have hr:poseRun (fullG ts) (q,j) ds=some z:=by simpa [he] using H
      have hp:u.1<ts.size:=(full_step_semantics C.stepAhead).1
      have Hhalo:=full_vacant_halo Hg Hd L hp C.headingBound C.stepAhead (Hclear [] (d::ds) rfl u.1 u.2 rfl)
      have hd:=Hdirs d (List.mem_cons_self)
      obtain ⟨b,bh,Ht,Hcar,Hb,Hb'⟩:=board_transport_lift Hw Hgoal Hhalo C hd he
      have Hd':∀ d∈ds,d<4:=fun d hh=>Hdirs d (List.mem_cons.mpr (Or.inr hh))
      have Hclear':∀ pre post,pre++post=ds→∀ x h,
          poseRun (fullG ts) (q,j) pre=some (x,h)→∀ k,InBall ts x k→Vacant (fullG ts) stock e v k:=by
        intro pre post hh x h Hrun k Hk
        apply Hclear (d::pre) post (by simp [hh]) x h _ k Hk
        simpa [poseRun,he] using Hrun
      obtain ⟨c,ch,Hpath,Hc,Hc',Hc''⟩:=ih hr Hd' Hclear' Hcar ⟨Hb,Hb'⟩
      exact ⟨c,ch,.cons ⟨d,hd,Ht⟩ Hpath,Hc,Hc',Hc''⟩

end HyperbolicBugma.OrientationTransport
