import OuterGapModule
import NetworkTransportLift
namespace HyperbolicBugma.OuterGapTransport
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.LockedBoardReturns HyperbolicBugma.RoomTransport
open HyperbolicBugma.StripRoutes HyperbolicBugma.OuterGapModule HyperbolicBugma.LockedInventory HyperbolicBugma.TransitionFrame HyperbolicBugma.SafeTransportNoWin

theorem transport_nowin {G:Geometry} {L:Layout} {labels:Nat→Nat→Option Node}
    {e eh v vh:Nat} {s t:State} {c:Config Stock} {d:Nat}
    (Hsize:L.size=G.rows.size) (H:Rep G L labels e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (Hhalo:∀ p h a ah,Carrier G s p h a ah→
      HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
    (hd:d<4) (ht:transition G s d=.ok (some t)):t.status≠1:=by
  obtain ⟨_,p,h,a,ah,_,hs,C,hp,ha⟩:=H
  have HH:=Hhalo p h a ah C
  let stock:=stationary L Stock.entities c.inventory e eh v vh
  have heq:s=make G.rows.size stock p h a ah:=by simpa [board,Hsize,stock] using hs
  have Hsent:Sentinel G s e eh v vh:=by rw [heq];exact make_sentinel Hg hp ha
  have HB:HaloBoard (Vacant G stock e v) s p a e v:=by rw [heq];exact make_halo
  exact halo_transport_noWin HH HB Hsent C hd ht


theorem local_project_transport {S:Instance} {w:Nat} (B:Bandwidth S w)
    {G:Geometry} {L:Layout} {labels:Nat→Nat→Option Node}
    {e eh v vh:Nat} {s t:State} {c:Config Stock} {d:Nat}
    (Hsize:L.size=G.rows.size) (H:Rep G L labels e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    (Hhalo:∀ p h a ah,Carrier G s p h a ah→
      HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
    (Hnode:∀ p h q nh, p=s.player→s.cells[p]!.h=h→labels p h=some c.pos→
      poseStep G p h d=some (q,nh)→∃ z,labels q nh=some z ∧
        Reach (PhysicalStep actualLongContract B) c ⟨z,c.inventory⟩)
    (hd:d<4) (ht:transition G s d=.ok (some t)) (hu:t.status=0∨t.status=1):
    ∃ c',Rep G L labels e eh v vh t c'∧Reach (PhysicalStep actualLongContract B) c c' :=by
  obtain ⟨Hinv,p,h,a,ah,hnode,Hs,HC,hp,ha⟩:=H
  have HH:=Hhalo p h a ah HC
  have hw:=stationary_well L Stock.entities c.inventory e eh v vh
  have hEq:s=StockBoardCore.make G.rows.size (stationary L Stock.entities c.inventory e eh v vh) p h a ah:=by
    simpa [board,Hsize] using Hs
  have hPlayer:p=s.player:=HC.player.symm
  have hHeading:s.cells[p]!.h=h:=congrArg Entity.h HC.hero
  rw [hEq] at HC ht
  obtain ⟨q,nh,b,bh,Hpose,He,Huc,Hq,Hb⟩:=board_transport_project hw Hg HH HC hd ht hu
  obtain ⟨z,Hnz,Hz⟩:=Hnode p h q nh hPlayer hHeading hnode Hpose
  exact ⟨⟨z,c.inventory⟩,⟨Hinv,q,nh,b,bh,Hnz,by simpa [board,Hsize] using He,Huc,Hq,Hb⟩,Hz⟩

/-- A two-cell gap in the global cut labeling may use auxiliary labels
for transport. The certificate rejoins the genuine cut representation
on every exit. No stock change or hidden first-return is postulated. -/
theorem outer_gap_safe {S:Instance} {w:Nat} (B:Bandwidth S w)
    {G:Geometry} {L:Layout} {labels aux:Nat→Nat→Option Node}
    {e eh v vh:Nat} {root:State} {c:Config Stock} {rev:Bool}
    (Hsize:L.size=G.rows.size)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal G (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (Hroot:Rep G L aux e eh v vh root c)
    (HauxExit:∀ s z,Rep G L aux e eh v vh s z→cut labels s=true→Rep G L labels e eh v vh s z)
    (Hinitial:∀ d<4,d≠(if rev then 0 else 2)→
      (step G root.player ((root.cells[root.player]!.h+d)%4)=none)∨
      ((∀ p h a ah,Carrier G root p h a ah→
        HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah) ∧
      (∀ p h q nh,p=root.player→root.cells[p]!.h=h→aux p h=some c.pos→poseStep G p h d=some (q,nh)→
        ∃ z,aux q nh=some z ∧ Reach (PhysicalStep actualLongContract B) c ⟨z,c.inventory⟩)))
    (Hinside:∀ s z,Rep G L aux e eh v vh s z→cut labels s=false→
      (∀ p h a ah,Carrier G s p h a ah→
        HaloGeometry (Vacant G (stationary L Stock.entities z.inventory e eh v vh) e v) G p h a ah) ∧
      (∀ d<4,∀ p h q nh,p=s.player→s.cells[p]!.h=h→aux p h=some z.pos→poseStep G p h d=some (q,nh)→
        ∃ y,aux q nh=some y ∧ Reach (PhysicalStep actualLongContract B) z ⟨y,z.inventory⟩)) :
    SafeModule actualLongContract B G (cut labels) (Rep G L labels e eh v vh) root c rev := by
  let I:=fun s=>∃ z,Rep G L aux e eh v vh s z∧Reach (PhysicalStep actualLongContract B) c z
  have helper (s:State) (z:Config Stock) (H:Rep G L aux e eh v vh s z)
      (Hz:Reach (PhysicalStep actualLongContract B) c z) (d:Nat) (hd:d<4)
      (Hhalo:∀ p h a ah,Carrier G s p h a ah→
        HaloGeometry (Vacant G (stationary L Stock.entities z.inventory e eh v vh) e v) G p h a ah)
      (Hnode:∀ p h q nh,p=s.player→s.cells[p]!.h=h→aux p h=some z.pos→poseStep G p h d=some (q,nh)→
        ∃ y,aux q nh=some y ∧ Reach (PhysicalStep actualLongContract B) z ⟨y,z.inventory⟩) :
      ∃ res,transition G s d=.ok res ∧ ∀ t,res=some t→t.status≠1 ∧ (t.status=0→I t):=by
    have goalH:=Hgoal _ H.1
    obtain ⟨res,Hres⟩:=transport_no_error Hsize H goalH hd Hhalo
    refine ⟨res,Hres,?_⟩
    intro t he
    have ht:transition G s d=.ok (some t):=Hres.trans (congrArg Except.ok he)
    refine ⟨transport_nowin Hsize H goalH Hhalo hd ht,?_⟩
    intro hL
    obtain ⟨y,Hy,Hr⟩:=local_project_transport B Hsize H goalH Hhalo Hnode hd ht (Or.inl hL)
    exact ⟨y,Hy,reach_trans Hz Hr⟩
  apply gap_safe_module B (I:=I)
  constructor
  · intro d hd hskip
    rcases Hinitial d hd hskip with Hb|⟨Hhalo,Hnode⟩
    · refine ⟨none,?_,?_⟩
      · rw [transition_mod]
        simp [transitionMod,Hb,rep_live Hroot]
      · intro t h; contradiction
    · exact helper root c Hroot (.refl _) d hd Hhalo Hnode
  · intro s ⟨z,H,Hz⟩ Hc d hd
    obtain ⟨Hhalo,Hnode⟩:=Hinside s z H Hc
    exact helper s z H Hz d hd Hhalo (Hnode d hd)
  · intro t ⟨z,H,Hz⟩ Hc
    exact ⟨z,HauxExit t z H Hc,Hz⟩

#print axioms outer_gap_safe
end HyperbolicBugma.OuterGapTransport
