import FullAtlasStepLaws
import FullBallManeuvers
import FullAtlasFootprint
import NetworkTransportLift
namespace HyperbolicBugma.WideRouteLift
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.GaugeManeuverSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse

theorem pose_target_step {g:Geometry} {p h d q nh:Nat}
    (H:poseStep g p h d=some (q,nh)) :
    ∃ td,step g p ((h+d)%4)=some (q,td) ∧ nh=(td+4-d)%4 := by
  obtain ⟨a,ah,t,td,ha,ht⟩:=pose_initial_steps H
  rw [CarrierProjection.poseStep_known ha ht] at H
  cases hs:step g t ((td+4-d)%4) with
  | none=>simp [hs] at H
  | some z=>
    rw [hs] at H
    change (if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (CarrierProjection.blocked a t) then none else some (t,((td+4-d)%4)))=some (q,nh) at H
    split at H
    · contradiction
    · obtain ⟨h1,h2⟩:=Prod.mk.inj (Option.some.inj H)
      exact ⟨td,by rw [←h1];exact ht,h2.symm⟩

/-- Wide vacant center paths, whose logical labels can be assigned to an
entire physical corridor rather than to a fixed orientation. -/
inductive WideRoute (ts:Array Frame) (stock:Nat→Option Entity) (e v:Nat) :
    Nat→Nat→Nat→Prop where
  | nil (p:Nat) : WideRoute ts stock e v p p 0
  | cons {p q r n:Nat} (Hwide:WideAt ts p)
      (Hclear:∀ j,InBall ts p j→Vacant (fullG ts) stock e v j)
      (Hedge:∃ d td,d<4∧step (fullG ts) p d=some (q,td))
      (tail:WideRoute ts stock e v q r n) : WideRoute ts stock e v p r (n+1)

/-- The full original carrier follows any finite wide route, one
actual input per center edge, without altering any dormant lock. -/
theorem wide_route_lift {ts:Array Frame} {stock:Nat→Option Entity} {e eh v vh p r n:Nat}
    (Hn:(ts.toList.map Frame.c0).Nodup)
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one)
    (L:StepLaws (fullG ts))
    (Hw:WellStock stock)
    (Hgoal:StockGoal (fullG ts) stock e eh v vh)
    (P:WideRoute ts stock e v p r n)
    {h a ah:Nat}
    (C:Carrier (fullG ts) (make (fullG ts).rows.size stock p h a ah) p h a ah)
    (Hfree:stock p=none∧stock a=none) :
    ∃ j b bh,
      Segments.Path (RawAction (fullG ts)) (make (fullG ts).rows.size stock p h a ah)
        (make (fullG ts).rows.size stock r j b bh) n ∧
      Carrier (fullG ts) (make (fullG ts).rows.size stock r j b bh) r j b bh ∧ stock r=none∧stock b=none := by
  induction P generalizing h a ah with
  | nil=>exact ⟨h,a,ah,.nil _,C,Hfree⟩
  | @cons p q r n Hwide Hclear Hedge tail ih=>
    obtain ⟨port,td,hport,he⟩:=Hedge
    let d:Nat:=(port+4-h)%4
    have hd:d<4:=by dsimp [d];omega
    have hdEq:(h+d)%4=port:=by dsimp [d];have := C.headingBound;omega
    obtain ⟨q',j,Hstep⟩:=wide_move Hwide Hn Hg Hd C.headingBound hd
    obtain ⟨td',he',_⟩:=pose_target_step Hstep
    rw [hdEq,he] at he'
    have Heq:q=q':=congrArg Prod.fst (Option.some.inj he')
    subst q'
    have HG:=full_vacant_halo Hg Hd L Hwide.1 C.headingBound C.stepAhead Hclear
    obtain ⟨b,bh,ht,Hcar,Hb,Hb'⟩:=board_transport_lift Hw Hgoal HG C hd Hstep
    obtain ⟨k,c,ch,Hpath,Hend,Hc,Hc'⟩:=ih Hcar ⟨Hb,Hb'⟩
    exact ⟨k,c,ch,.cons ⟨d,hd,ht⟩ Hpath,Hend,Hc,Hc'⟩

end HyperbolicBugma.WideRouteLift
