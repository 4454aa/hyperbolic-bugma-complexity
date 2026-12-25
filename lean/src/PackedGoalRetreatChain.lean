import PackedGoalRetreatMake
namespace HyperbolicBugma.PackedGoalRetreatChain
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.PackedGoalRetreatMake HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
set_option maxHeartbeats 300000

theorem retreat_chain {g:Geometry} {stock:Nat→Option Entity} {e eh v vh:Nat}
    (hrec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4))
    (G:StockGoal g stock e eh v vh) {idx head:Nat→Nat}
    (hb:∀ i<18,idx i<g.rows.size)
    (hh:∀ i<18,head i<4)
    (hf:∀ i<18,stock (idx i)=none ∧ idx i≠e∧idx i≠v)
    (hd:∀ i j,i<18→j<18→i≠j→idx i≠idx j)
    (hs:∀ i<17,step g (idx i) (head i)=some (idx (i+1),head (i+1))) :
    ∀ k:Nat,k+1<17→
    Carrier g (make g.rows.size stock (idx (k+1)) (head (k+1)) (idx (k+2)) (head (k+2)))
      (idx (k+1)) (head (k+1)) (idx (k+2)) (head (k+2))→
    Segments.Path (RawAction g)
      (make g.rows.size stock (idx (k+1)) (head (k+1)) (idx (k+2)) (head (k+2)))
      (make g.rows.size stock (idx 1) (head 1) (idx 2) (head 2)) k ∧
    Carrier g (make g.rows.size stock (idx 1) (head 1) (idx 2) (head 2)) (idx 1) (head 1) (idx 2) (head 2) := by
  intro k
  induction k with
  | zero=>intro hk H;exact ⟨.nil _,H⟩
  | succ k ih=>
    intro hk H
    have HP:=hf (k+1+1) (by omega)
    have HA:=hf (k+1+2) (by omega)
    have HQ:=hf (k+1) (by omega)
    obtain ⟨hmove,Hnext⟩:=retreat_make hrec H G (hs (k+1) (by omega)) HP.1 HA.1 HQ.1 (hb _ (by omega))
      (hd _ _ (by omega) (by omega) (by omega)) (hd _ _ (by omega) (by omega) (by omega))
      (hh _ (by omega)) HP.2 HA.2 HQ.2
    obtain ⟨P,C⟩:=ih (by omega) Hnext
    exact ⟨.cons ⟨2,by decide,hmove⟩ P,C⟩

end HyperbolicBugma.PackedGoalRetreatChain
