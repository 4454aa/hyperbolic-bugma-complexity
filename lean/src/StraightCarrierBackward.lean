import StraightCarrierLift
namespace HyperbolicBugma.StraightCarrierBackward
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.BoardTransport HyperbolicBugma.RemoteSettlement HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.CarrierProjection
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.WideOrientationLift HyperbolicBugma.StraightCarrierLift
attribute [local irreducible] fullG
set_option maxRecDepth 10000
set_option maxHeartbeats 150000

/-- Walk backwards along an outward straight axis without changing the
carrier's reversed orientation. No room for turning is needed at the cut. -/
theorem straight_backward_lift {ts:Array Frame} {stock:Nat→Option Entity} {e eh v vh:Nat}
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one)
    (L:StepLaws (fullG ts)) (Hw:WellStock stock) (Hgoal:StockGoal (fullG ts) stock e eh v vh)
    {u z:Nat×Nat} {n:Nat} (P:ClearStraight ts stock e v u z n)
    {a ah:Nat}
    (C:Carrier (fullG ts) (make (fullG ts).rows.size stock u.1 ((u.2+2)%4) a ah) u.1 ((u.2+2)%4) a ah)
    (Hfree:stock u.1=none∧stock a=none) :
    ∃ b bh,Segments.Path (RawAction (fullG ts))
      (make (fullG ts).rows.size stock u.1 ((u.2+2)%4) a ah)
      (make (fullG ts).rows.size stock z.1 ((z.2+2)%4) b bh) n ∧
      Carrier (fullG ts) (make (fullG ts).rows.size stock z.1 ((z.2+2)%4) b bh) z.1 ((z.2+2)%4) b bh∧stock z.1=none∧stock b=none:=by
  induction P generalizing a ah with
  | nil=>exact ⟨a,ah,.nil _,C,Hfree⟩
  | @cons p h q j n z hh hc hs tail ih=>
    have hj:=L.headings _ _ _ _ hs
    have Hfirst:step (fullG ts) p ((((h+2)%4)+2)%4)=some (q,j):=by
      rw [show (((h+2)%4)+2)%4=h by omega];exact hs
    have Hback:=reciprocal_heading L hh hs
    have Hpose:poseStep (fullG ts) p ((h+2)%4) 2=some (q,((j+2)%4)):=by
      rw [poseStep_known C.stepAhead Hfirst]
      simp [Hback]
    have hp:p<ts.size:=(full_step_semantics hs).1
    have Hhalo:=full_vacant_halo Hg Hd L hp C.headingBound C.stepAhead hc
    obtain ⟨b',bh',Ht,Hcar,Hb,Hb'⟩:=board_transport_lift Hw Hgoal Hhalo C (by decide) Hpose
    obtain ⟨c,ch,Hpath,Hc,Hc',Hc''⟩:=ih Hcar ⟨Hb,Hb'⟩
    exact ⟨c,ch,.cons ⟨2,by decide,Ht⟩ Hpath,Hc,Hc',Hc''⟩

end HyperbolicBugma.StraightCarrierBackward
