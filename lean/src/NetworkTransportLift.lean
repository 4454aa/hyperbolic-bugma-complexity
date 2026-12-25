import NetworkBoardRep
import BoardGoalFinish
namespace HyperbolicBugma.NetworkTransportLift
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.LockedBoardReturns HyperbolicBugma.LockedInventory
open HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions HyperbolicBugma.BoardTransport
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.Segments HyperbolicBugma.RoomTransport HyperbolicBugma.NetworkBoardRep

/-- A witnessed safe pose edge of the real global map lifts to its
exact original engine step, preserving all dormant stock. -/
theorem lift_transport {G : Geometry} {L : Layout}
    {nodeAt : Nat→Nat→Option Node} {e eh v vh : Nat} {s : State} {c : Config Stock}
    (Hsize:L.size=G.rows.size)
    (H:NetworkBoardRep.Rep G L nodeAt e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    {p h a ah d q nh:Nat}
    (HC:Carrier G s p h a ah)
    (Hhalo:HyperbolicBugma.HaloTransport.HaloGeometry
        (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
    (hd:d<4) (Hpose:poseStep G p h d=some (q,nh))
    {z:Node} (Hnode:nodeAt q nh=some z) :
    ∃ u, Segments.Path (RawAction G) s u 1 ∧ NetworkBoardRep.Rep G L nodeAt e eh v vh u ⟨z,c.inventory⟩ := by
  obtain ⟨Hinv,p',h',a',ah',hnode,Hs,HC',hp,ha⟩:=H
  have Hp : p'=p := HC'.player.symm.trans HC.player
  subst p'
  have Hh : h'=h := congrArg Entity.h (HC'.hero.symm.trans HC.hero)
  subst h'
  have Hah : a'=a ∧ ah'=ah := Prod.mk.inj (Option.some.inj (HC'.stepAhead.symm.trans HC.stepAhead))
  obtain ⟨H1,H2⟩:=Hah
  subst a'; subst ah'
  have hw:=stationary_well L Stock.entities c.inventory e eh v vh
  have hEq:s=StockBoardCore.make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) p h a ah:=by
    simpa [board,Hsize] using Hs
  rw [hEq] at HC
  obtain ⟨b,bh,Ht,Huc,Hq,Hb⟩:=board_transport_lift hw Hg Hhalo HC hd Hpose
  let u:=StockBoardCore.make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) q nh b bh
  refine ⟨u,Segments.Path.cons ⟨d,hd,?_⟩ (Segments.Path.nil u),?_⟩
  · rw [hEq];exact Ht
  · exact ⟨Hinv,q,nh,b,bh,Hnode,by simp [u,board,Hsize],Huc,Hq,Hb⟩

/-- A designated goal carrier can finish through the actual original
damage and settlement rule in one action, with arbitrary valid stock. -/
theorem finish_at_carrier {G : Geometry} {L : Layout}
    {nodeAt : Nat→Nat→Option Node} {e eh v vh : Nat} {s : State} {c : Config Stock}
    (Hsize:L.size=G.rows.size)
    (H:NetworkBoardRep.Rep G L nodeAt e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (Hexit:∀ p h a ah,Carrier G s p h a ah→∃ d td,d<4 ∧ step G p ((h+d)%4)=some (e,td)) :
    ∃ t n,t.status=1∧Segments.Path (RawAction G) s t n := by
  obtain ⟨Hinv,p,h,a,ah,hnode,Hs,HC,hp,ha⟩:=H
  obtain ⟨d,td,hd,Hstep⟩:=Hexit p h a ah HC
  have hEq:s=StockBoardCore.make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) p h a ah:=by
    simpa [board,Hsize] using Hs
  rw [hEq] at HC
  obtain ⟨t,Hpath,Hwin⟩:=HyperbolicBugma.BoardGoalFinish.goal_finish Hg hp ha HC hd Hstep
  exact ⟨t,1,Hwin,by rwa [hEq]⟩

end HyperbolicBugma.NetworkTransportLift
