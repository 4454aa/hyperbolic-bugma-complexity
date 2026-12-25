import RestrictedActualFrame
import NetworkBoardRep
import ModuleTailFacts
namespace HyperbolicBugma.BoardGoodInitial
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CellList
open HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.StockBoardCore HyperbolicBugma.NetworkBoardRep HyperbolicBugma.CarrierActions
open HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.StripStockCore HyperbolicBugma.StripRoutes
open HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel HyperbolicBugma.FullBridge
open HyperbolicBugma.PushFrame

theorem fold_heart_or_empty {xs:List Object} {q:Nat} {a:Entity}
    (Ha:a.id=0∨heart a.id=true) (Hxs:∀ o∈xs,heart o.2.1=true) :
    (xs.foldl (readObj q) a).id=0∨heart (xs.foldl (readObj q) a).id=true := by
  induction xs generalizing a with
  | nil=>exact Ha
  | cons o xs ih=>
    rw [List.foldl_cons]
    apply ih
    · unfold readObj
      split
      · exact Or.inr (Hxs o (by simp))
      · exact Ha
    · intro o ho;exact Hxs o (by simp [ho])

theorem parked_allowed {r:Stock} (Hr:r∈inventory) (q:Nat) : allowedEntity (parked r.entities q) := by
  have H: (objectCell r.entities q).id=0∨heart (objectCell r.entities q).id=true :=
    fold_heart_or_empty (Or.inl rfl) (fun o ho=>(stock_facts Hr ho).2)
  unfold allowedEntity parked mapEntity
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rcases H with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · split
    · decide
    · unfold heading;omega
  · intro h
    simp [h]

theorem stationary_allowed {L:Layout} {stocks:Nat→Stock}
    (Hw:∀ i,stocks i∈inventory) {e eh v vh q:Nat} (Heh:eh<4) (Hvh:vh<4) :
    allowedEntity ((stationary L Stock.entities stocks e eh v vh q).getD default) := by
  unfold stationary
  cases he:L.owner q with
  | none=>
    simp only [goalStock]
    split
    · simpa [allowedEntity,enemy,heart] using Heh
    · split
      · simpa [allowedEntity,enemy,heart] using Hvh
      · simp [allowedEntity]; decide
  | some x=>
    obtain ⟨i,p⟩:=x
    rw [normalizedOption_get]
    exact parked_allowed (Hw i) p

theorem rep_good {G:Geometry} {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {e eh v vh:Nat} {s:State} {c:Config Stock}
    (Hsize:L.size=G.rows.size) (Heh:eh<4) (Hvh:vh<4)
    (Hrep:Rep G L nodeAt e eh v vh s c) : goodState G.rows.size s := by
  obtain ⟨Hw,p,h,a,ah,_,Hs,C,Hfreep,Hfreea⟩:=Hrep
  have Hs':s=make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) p h a ah:=by
    simpa [board,Hsize] using Hs
  refine ⟨by rw [Hs',make_size],?_,by rw [C.status];decide,?_⟩
  · rw [C.player,←Hsize]
    have Hp:=C.pBound
    rw [Hs',make_size] at Hp
    exact Hsize.symm ▸ Hp
  · intro q hq
    rw [Hs',read_make hq]
    unfold stockCell
    split
    · simp [allowedEntity,C.headingBound]
    · split
      · simp [allowedEntity,heart,C.attachedHeadingBound]
      · exact stationary_allowed Hw Heh Hvh

theorem rep_initial_typed {G:Geometry} {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {e eh v vh:Nat} {s:State} {c:Config Stock}
    (Hsize:L.size=G.rows.size) (Heh:eh<4) (Hvh:vh<4)
    (Hrep:Rep G L nodeAt e eh v vh s c) :
    ∃ t, stateOf G.rows.size s=some t ∧ Rel s t ∧ goodState G.rows.size s := by
  have Hg:=rep_good Hsize Heh Hvh Hrep
  obtain ⟨t,ht,_⟩:=stateOf_good Hg
  exact ⟨t,ht,from_stateOf Hg ht,Hg⟩

end HyperbolicBugma.BoardGoodInitial
