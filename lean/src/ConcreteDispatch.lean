import ActualTypedReduction
import NetworkTransportLift
import BoardGoalFinish

namespace HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.LongLock HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.LockedBoardReturns HyperbolicBugma.StockBoardCore
open HyperbolicBugma.LockedInventory HyperbolicBugma.GoalAttack
open HyperbolicBugma.CarrierActions HyperbolicBugma.BoardTransport HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.RoomTransport HyperbolicBugma.HaloTransport
open HyperbolicBugma.CarrierProjection HyperbolicBugma.TransitionFrame HyperbolicBugma.StripRoutes

/-- Concrete one-step alternatives. All accepted action directions in the
assembled frame atlas must have one of these simple local certificates;
the global proof no longer manipulates the geometry of module interiors. -/
inductive LocalCase {S:Instance} {w:Nat} (B:Bandwidth S w)
    (G:Geometry) (L:Layout) (nodeAt:Nat→Nat→Option Node) (e eh v vh:Nat)
    (s:State) (c:Config Stock) (d:Nat) : Prop where
  | blocked (H:step G s.player ((s.cells[s.player]!.h+d)%4)=none) : LocalCase B G L nodeAt e eh v vh s c d
  | transport
      (Hhalo:∀ p h a ah,Carrier G s p h a ah→
        HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
      (Hnode:∀ p h q nh,nodeAt p h=some c.pos→poseStep G p h d=some (q,nh)→
        ∃ z,nodeAt q nh=some z ∧ Reach (PhysicalStep actualLongContract B) c ⟨z,c.inventory⟩) :
      LocalCase B G L nodeAt e eh v vh s c d
  | goal (Hpos:c.pos=loc B .goal)
      (Hstep:∀ p h a ah,Carrier G s p h a ah→∃ td,step G p ((h+d)%4)=some (e,td)) :
      LocalCase B G L nodeAt e eh v vh s c d
  | module (rev:Bool) (Hskip:d≠(if rev then 0 else 2))
      (M:SafeModule actualLongContract B G (cut nodeAt) (Rep G L nodeAt e eh v vh) s c rev) :
      LocalCase B G L nodeAt e eh v vh s c d

theorem transport_no_error {G:Geometry} {L:Layout} {nodeAt:Nat→Nat→Option Node}
    {e eh v vh:Nat} {s:State} {c:Config Stock}
    (Hsize:L.size=G.rows.size) (H:NetworkBoardRep.Rep G L nodeAt e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    {d:Nat} (hd:d<4)
    (Hhalo:∀ p h a ah,Carrier G s p h a ah→
      HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah) :
    ∃ t,transition G s d=.ok t := by
  obtain ⟨_,p,h,a,ah,_,Hs,C,hp,ha⟩:=H
  have HG:=Hhalo p h a ah C
  let stock:=stationary L Stock.entities c.inventory e eh v vh
  have heq:s=make G.rows.size stock p h a ah:=by simpa [stock,board,Hsize] using Hs
  have Hsent:Sentinel G s e eh v vh:=by rw [heq];exact make_sentinel Hg hp ha
  have HB:HaloBoard (Vacant G stock e v) s p a e v:=by rw [heq];exact make_halo
  have hex:=halo_transport_exact HG HB Hsent C.player C.status C.hero C.attach hd
  cases ht:transition G s d with
  | error err=>rw [ht] at hex;contradiction
  | ok t=>exact ⟨t,rfl⟩

theorem goal_result {S:Instance} {w:Nat} (B:Bandwidth S w)
    {G:Geometry} {L:Layout} {nodeAt:Nat→Nat→Option Node} {e eh v vh:Nat} {s:State} {c:Config Stock}
    (Hsize:L.size=G.rows.size) (H:NetworkBoardRep.Rep G L nodeAt e eh v vh s c)
    (Hg:StockGoal G (stationary L Stock.entities c.inventory e eh v vh) e eh v vh)
    {d:Nat} (hd:d<4)
    (Hstep:∀ p h a ah,Carrier G s p h a ah→∃ td,step G p ((h+d)%4)=some (e,td)) :
    ∃ t,transition G s d=.ok (some t) ∧ t.status=1 := by
  obtain ⟨_,p,h,a,ah,_,Hs,C,hp,ha⟩:=H
  obtain ⟨td,Ht⟩:=Hstep p h a ah C
  let stock:=stationary L Stock.entities c.inventory e eh v vh
  have heq:s=make G.rows.size stock p h a ah:=by simpa [stock,board,Hsize] using Hs
  have Hsent:Sentinel G s e eh v vh:=by rw [heq];exact make_sentinel Hg hp ha
  have hpS:stock p=none:=hp
  have haS:stock a=none:=ha
  have H0:stock e=some ⟨11,eh⟩:=Hg.enemyAt
  have H1:stock v=some ⟨101,vh⟩:=Hg.supportAt
  have hep:e≠p:=by intro He;rw [He,hpS] at H0;contradiction
  have hea:e≠a:=by intro He;rw [He,haS] at H0;contradiction
  have hvp:v≠p:=by intro He;rw [He,hpS] at H1;contradiction
  have hva:v≠a:=by intro He;rw [He,haS] at H1;contradiction
  let t:={attackedState s e v a ah with status:=1}
  exact ⟨t,goal_attack_win C Hsent hd Ht hep hvp hea hva,rfl⟩

theorem dispatch_of_cases {S:Instance} {w:Nat} (B:Bandwidth S w)
    {G:Geometry} {L:Layout} {nodeAt:Nat→Nat→Option Node} {e eh v vh:Nat}
    (Hsize:L.size=G.rows.size)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal G (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (Hcases:∀ s c d,Rep G L nodeAt e eh v vh s c→d<4→LocalCase B G L nodeAt e eh v vh s c d) :
    SafeDispatch actualLongContract B G (cut nodeAt) (Rep G L nodeAt e eh v vh) := by
  constructor
  · intro s c H d hd
    cases Hcases s c d H hd with
    | blocked Hblock=>
      refine ⟨none,?_⟩
      rw [transition_mod]
      simp [transitionMod,Hblock,rep_live H]
    | transport Hhalo Hnode=>exact transport_no_error Hsize H (Hgoal _ H.1) hd Hhalo
    | goal Hpos Hstep=>
      obtain ⟨t,ht,_⟩:=goal_result B Hsize H (Hgoal _ H.1) hd Hstep
      exact ⟨some t,ht⟩
    | module rev Hskip M=>
      have hs:((none:Option State).isNone && d==(if rev then 0 else 2))=false:=by simp [Hskip]
      exact M.noError ModuleRun.nil rfl hd hs
  · intro s c u d H hd ht hu
    cases Hcases s c d H hd with
    | blocked Hblock=>
      rw [transition_mod] at ht
      simp [transitionMod,Hblock,rep_live H] at ht
    | transport Hhalo Hnode=>
      exact Or.inl (project_transport B Hsize H (Hgoal _ H.1) hd ht hu Hhalo Hnode)
    | goal Hpos Hstep=>
      obtain ⟨t,ht',hwin⟩:=goal_result B Hsize H (Hgoal _ H.1) hd Hstep
      have he:t=u:=Option.some.inj (Except.ok.inj (ht'.symm.trans ht))
      subst u
      exact Or.inr (Or.inl ⟨hwin,c,Hpos,Reach.refl _⟩)
    | module rev Hskip M=>
      exact Or.inr (Or.inr ⟨rev,Hskip,M⟩)

end HyperbolicBugma.ConcreteDispatch
