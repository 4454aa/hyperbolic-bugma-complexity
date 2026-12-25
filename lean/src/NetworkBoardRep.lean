import ModuleContextAssembly
import ModuleReturnBoard
import BoardTransport
import StripCrossingView

namespace HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.LockedBoardReturns HyperbolicBugma.LockedInventory
open HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions HyperbolicBugma.BoardTransport
open HyperbolicBugma.StripRoutes HyperbolicBugma.StripStockCore

/-- The physical global state is represented by a cut pose or vacant
transport pose labeled by a deterministic finite map, with precisely
the actual stock of each lock. During a module visit the representation
may fail; the first-return theorem reconstructs it literally. -/
def Rep (G : Geometry) (L : Layout) (nodeAt : Nat→Nat→Option Node)
    (e eh v vh : Nat) (s : State) (c : Config Stock) : Prop :=
  (∀ i,c.inventory i∈inventory) ∧
  ∃ p h a ah,nodeAt p h=some c.pos ∧
    s=board L Stock.entities c.inventory e eh v vh p h a ah ∧
    Carrier G s p h a ah ∧
    stationary L Stock.entities c.inventory e eh v vh p=none ∧
    stationary L Stock.entities c.inventory e eh v vh a=none

theorem rep_live {G : Geometry} {L : Layout} {nodeAt : Nat→Nat→Option Node}
    {e eh v vh : Nat} {s : State} {c : Config Stock}
    (H:Rep G L nodeAt e eh v vh s c) : s.status=0 := by
  obtain ⟨_,p,h,a,ah,_,_,HC,_,_⟩:=H
  exact HC.status

/-- The global cut predicate depends only on whether the actual current
carrier pose is in the finite map of logical vertices. -/
def cut (nodeAt : Nat→Nat→Option Node) (s : State) : Bool :=
  (nodeAt s.player s.cells[s.player]!.h).isSome

theorem rep_cut {G : Geometry} {L : Layout} {nodeAt : Nat→Nat→Option Node}
    {e eh v vh : Nat} {s : State} {c : Config Stock}
    (H:Rep G L nodeAt e eh v vh s c) : cut nodeAt s=true := by
  obtain ⟨_,p,h,a,ah,hnode,_,HC,_,_⟩:=H
  unfold cut
  rw [HC.player,HC.hero]
  exact (Option.isSome_iff_exists.mpr ⟨c.pos,hnode⟩)

/-- All four directions of actual transport can be projected exactly:
either the representation stutters in a logical vertex or follows
one or more legal strip edges; stocks cannot change. The only
geometry fields below concern the one-step pose graph. -/
theorem project_transport {K:LockContract Stock} {S:HyperbolicBugma.GadgetSource.Instance} {w:Nat}
    (B:HyperbolicBugma.GadgetSource.Bandwidth S w) {G : Geometry} {L : Layout}
    {nodeAt : Nat→Nat→Option Node} {e eh v vh : Nat} {s u : State} {c : Config Stock}
    (Hsize:L.size=G.rows.size)
    (H:Rep G L nodeAt e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    {d:Nat} (hd:d<4) (ht:transition G s d=.ok (some u)) (hu:u.status=0∨u.status=1)
    (Hhalo:∀ p h a ah,Carrier G s p h a ah→
       HyperbolicBugma.HaloTransport.HaloGeometry
        (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
    (Hnode:∀ p h q nh,nodeAt p h=some c.pos→
      HyperbolicBugma.RoomTransport.poseStep G p h d=some (q,nh)→
      ∃ z,nodeAt q nh=some z ∧
        HyperbolicBugma.RouteContraction.Reach (PhysicalStep K B) c ⟨z,c.inventory⟩) :
    ∃ c',Rep G L nodeAt e eh v vh u c'∧
      HyperbolicBugma.RouteContraction.Reach (PhysicalStep K B) c c' := by
  obtain ⟨Hinv,p,h,a,ah,hnode,Hs,HC,hp,ha⟩:=H
  have HH:=Hhalo p h a ah HC
  have hw:=stationary_well L Stock.entities c.inventory e eh v vh
  have hEq:s=StockBoardCore.make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) p h a ah:=by
    simpa [board,Hsize] using Hs
  rw [hEq] at HC ht
  obtain ⟨q,nh,b,bh,Hpose,He,Huc,Hq,Hb⟩:=board_transport_project hw Hg HH HC hd ht hu
  obtain ⟨z,Hnz,Hz⟩:=Hnode p h q nh hnode Hpose
  exact ⟨⟨z,c.inventory⟩,⟨Hinv,q,nh,b,bh,Hnz,by simpa [board,Hsize] using He,Huc,Hq,Hb⟩,Hz⟩

end HyperbolicBugma.NetworkBoardRep
