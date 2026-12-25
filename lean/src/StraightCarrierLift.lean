import WideOrientationLift
namespace HyperbolicBugma.StraightCarrierLift
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.BoardTransport HyperbolicBugma.RemoteSettlement HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.CarrierProjection
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.WideOrientationLift
attribute [local irreducible] fullG
set_option maxRecDepth 10000
set_option maxHeartbeats 150000

theorem reciprocal_heading {G:Geometry} (L:StepLaws G) {p h q j:Nat} (hh:h<4)
    (Hs:step G p h=some (q,j)) : step G q ((j+2)%4)=some (p,((h+2)%4)) := by
  obtain ⟨x,Hx⟩:=L.reciprocal _ _ _ _ Hs
  obtain ⟨y,Hy⟩:=L.reciprocal _ _ _ _ Hx
  have hx:=L.headings _ _ _ _ Hx
  have he:=L.injectPorts p h ((x+2)%4) q j y hh (by omega) Hs Hy
  have he':x=(h+2)%4:=by omega
  simpa only [he'] using Hx

def reversed (u:Nat×Nat) : Nat×Nat := (u.1,(u.2+2)%4)

/-- The protected narrow tail is a straight path. Each center's complete
radius-three set of actual open cells is vacant of stationary stock.
No large maneuver room is needed on the tail itself. -/
inductive ClearStraight (ts:Array Frame) (stock:Nat→Option Entity) (e v:Nat) :
    (Nat×Nat)→(Nat×Nat)→Nat→Prop where
  | nil (u:Nat×Nat) (hh:u.2<4)
      (clear:∀ j,InBall ts u.1 j→Vacant (fullG ts) stock e v j) : ClearStraight ts stock e v u u 0
  | cons {p h q j n:Nat} {z:Nat×Nat} (hh:h<4)
      (clear:∀ x,InBall ts p x→Vacant (fullG ts) stock e v x)
      (Hstep:step (fullG ts) p h=some (q,j))
      (tail:ClearStraight ts stock e v (q,j) z n) :
      ClearStraight ts stock e v (p,h) z (n+1)

theorem clear_at_start {ts stock e v u z n} (P:ClearStraight ts stock e v u z n) :
    ∀ j,InBall ts u.1 j→Vacant (fullG ts) stock e v j := by
  cases P <;> assumption

theorem clear_at_end {ts stock e v u z n} (P:ClearStraight ts stock e v u z n) :
    ∀ j,InBall ts z.1 j→Vacant (fullG ts) stock e v j := by
  induction P with
  | nil _ _ hc=>exact hc
  | cons _ _ _ _ ih=>exact ih

theorem straight_heading_start {ts stock e v u z n} (P:ClearStraight ts stock e v u z n) : u.2<4 := by
  cases P <;> assumption
theorem straight_heading_end {ts stock e v u z n} (P:ClearStraight ts stock e v u z n) : z.2<4 := by
  induction P with
  | nil _ hh _=>exact hh
  | cons _ _ _ _ ih=>exact ih

theorem straight_append {ts stock e v u z n} (P:ClearStraight ts stock e v u z n)
    {r m} (Q:ClearStraight ts stock e v z r m) : ClearStraight ts stock e v u r (n+m) := by
  induction P with
  | nil=>simpa using Q
  | cons hh hc hs _ ih=>
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ClearStraight.cons hh hc hs (ih Q)

theorem straight_reverse {ts stock e v u z n} (L:StepLaws (fullG ts)) (P:ClearStraight ts stock e v u z n) :
    ClearStraight ts stock e v (reversed z) (reversed u) n := by
  induction P with
  | nil u hh hc=>exact ClearStraight.nil _ (by unfold reversed;omega) hc
  | @cons p h q j n z hh hc hs tail ih=>
    have Hh:(j+2)%4<4:=by omega
    have Hg:((h+2)%4)<4:=by omega
    have Hrev:=reciprocal_heading L hh hs
    have HclearQ:∀ x,InBall ts q x→Vacant (fullG ts) stock e v x:=@clear_at_start ts stock e v (q,j) z n tail
    have Hr:ClearStraight ts stock e v (q,(j+2)%4) (p,(h+2)%4) 1:=
      @ClearStraight.cons ts stock e v q ((j+2)%4) p ((h+2)%4) 0 (p,(h+2)%4) Hh HclearQ Hrev (ClearStraight.nil (p,(h+2)%4) Hg hc)
    change ClearStraight ts stock e v (reversed z) (q,(j+2)%4) n at ih
    change ClearStraight ts stock e v (reversed z) (p,(h+2)%4) (n+1)
    exact straight_append ih Hr

theorem straight_has_start {ts stock e v u z n} (P:ClearStraight ts stock e v u z n)
    (H:∃ q j,step (fullG ts) z.1 z.2=some (q,j)) :
    ∃ q j,step (fullG ts) u.1 u.2=some (q,j) := by
  cases P with
  | nil=>exact H
  | cons hh hc hs tail=>exact ⟨_,_,hs⟩

theorem straight_route_lift {ts:Array Frame} {stock:Nat→Option Entity} {e eh v vh:Nat}
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one)
    (L:StepLaws (fullG ts)) (Hw:WellStock stock) (Hgoal:StockGoal (fullG ts) stock e eh v vh)
    {u z:Nat×Nat} {n:Nat} (P:ClearStraight ts stock e v u z n)
    (Hend:∃ q j,step (fullG ts) z.1 z.2=some (q,j))
    {a ah:Nat}
    (C:Carrier (fullG ts) (make (fullG ts).rows.size stock u.1 u.2 a ah) u.1 u.2 a ah)
    (Hfree:stock u.1=none∧stock a=none) :
    ∃ b bh,Segments.Path (RawAction (fullG ts))
      (make (fullG ts).rows.size stock u.1 u.2 a ah)
      (make (fullG ts).rows.size stock z.1 z.2 b bh) n ∧
      Carrier (fullG ts) (make (fullG ts).rows.size stock z.1 z.2 b bh) z.1 z.2 b bh ∧ stock z.1=none∧stock b=none := by
  induction P generalizing a ah with
  | nil=>exact ⟨a,ah,.nil _,C,Hfree⟩
  | @cons p h q j n z hh hc hs tail ih=>
    obtain ⟨b,bh,Hnext⟩:=straight_has_start tail Hend
    have hj:=L.headings _ _ _ _ hs
    have Hfirst:step (fullG ts) p ((h+0)%4)=some (q,j):=by simpa [Nat.mod_eq_of_lt hh] using hs
    have Hpose:poseStep (fullG ts) p h 0=some (q,j):=by
      rw [poseStep_known hs Hfirst]
      simp [Nat.mod_eq_of_lt hj,Hnext]
    have hp:p<ts.size:=(full_step_semantics hs).1
    have Hhalo:=full_vacant_halo Hg Hd L hp C.headingBound C.stepAhead hc
    obtain ⟨b',bh',Ht,Hcar,Hb,Hb'⟩:=board_transport_lift Hw Hgoal Hhalo C (by decide) Hpose
    obtain ⟨c,ch,Hpath,Hc,Hc',Hc''⟩:=ih Hend Hcar ⟨Hb,Hb'⟩
    exact ⟨c,ch,.cons ⟨0,by decide,Ht⟩ Hpath,Hc,Hc',Hc''⟩

end HyperbolicBugma.StraightCarrierLift
