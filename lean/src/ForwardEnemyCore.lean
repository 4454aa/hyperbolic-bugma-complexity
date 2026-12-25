import ForwardEnemyMove
import CarrierNormalization
import HaloGraph
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RawCarrier HyperbolicBugma.CarrierActions
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.RoomTransport
set_option maxHeartbeats 1000000

/-- A forward move with blank destination may have the stationary enemy
as the following scan stopper. No enemy is written and none is damaged. -/
theorem forward_nonheart_exact {g : Geometry} {s : State}
    {p h a ah b bh e eh v vh : Nat} (L : StepLaws g) (C : Carrier g s p h a ah)
    (G : Sentinel g s e eh v vh) (Hnorm : EmptyNormalized s)
    (hs : step g a ah=some (b,bh)) (hb : b<s.cells.size) (hb0 : s.cells[b]!.id=0)
    (hpG : p≠e ∧ p≠v) (haG : a≠e ∧ a≠v) (hbG : b≠e ∧ b≠v)
    (hstop : ∀ j jh,step g b bh=some (j,jh)→j<s.cells.size ∧ heart s.cells[j]!.id=false) :
    let t:=movedHero (movedHeart s a b bh) p a ah
    transition g s 0=.ok (some t) ∧ Carrier g t a ah b bh ∧
    Sentinel g t e eh v vh ∧ t.cells.size=s.cells.size ∧
    (∀ j<s.cells.size,restCell t a b j=restCell s p a j) ∧ EmptyNormalized t := by
  have hbp:=straight_noBack L C.stepAhead hs
  have hba:=Ne.symm (L.noLoop _ _ _ _ hs)
  have hbh:=L.headings _ _ _ _ hs
  have hnext : ∀ j jh,step g b bh=some (j,jh)→j≠a ∧ j≠b :=
    fun j jh hj=>⟨straight_noBack L hs hj,Ne.symm (L.noLoop _ _ _ _ hj)⟩
  obtain ⟨ht,Ct,Gt,hsz⟩:=forward_nonheart_move C G hs hb hb0 hpG haG hbG hbp hba hbh hnext hstop
  exact ⟨ht,Ct,Gt,hsz,fun j hj=>forward_rest C.pBound hj C.distinct hbp hba hb0,
    normalized_movedHero (normalized_movedHeart Hnorm)⟩
end HyperbolicBugma.HaloTransport
