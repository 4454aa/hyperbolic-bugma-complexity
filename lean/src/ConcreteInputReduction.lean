import ConcreteLift
import BoardGoodInitial
import ActualInputWinning

namespace HyperbolicBugma.ConcreteInputReduction
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.ConcreteLift HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.CarrierActions HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport
open HyperbolicBugma.LockedBoardReturns HyperbolicBugma.RegionalSnapshot HyperbolicBugma.FullBridge
open HyperbolicBugma.RestrictedStateRel HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullGeometry HyperbolicBugma.Physical
open HyperbolicBugma.BoardGoodInitial HyperbolicBugma.ActualInputStep
open HyperbolicBugma.GuardGeometry HyperbolicBugma.LockedInventory HyperbolicBugma.StripRoutes HyperbolicBugma.RestrictedPathBridge HyperbolicBugma.LocalGeometry

structure ConcreteData {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    (fs:Array Frame) (L:Layout) (nodeAt:Nat→Nat→Option Node) (e eh v vh:Nat) (init:Game.State) : Prop where
  size:L.size=(fullG fs).rows.size
  enemyHeading:eh<4
  supportHeading:vh<4
  initial:Rep (fullG fs) L nodeAt e eh v vh init (initialPhysical actualLongContract B)
  goal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG fs) (stationary L Stock.entities stocks e eh v vh) e eh v vh
  cases:∀ s c d,Rep (fullG fs) L nodeAt e eh v vh s c→d<4→LocalCase B (fullG fs) L nodeAt e eh v vh s c d
  lifts:LiftCases B (fullG fs) (Rep (fullG fs) L nodeAt e eh v vh)
  finish:∀ {s c},Rep (fullG fs) L nodeAt e eh v vh s c→c.pos=loc B .goal→clean actualLongContract c→
    ∃ t n,t.status=1∧Segments.Path (RawAction (fullG fs)) s t n

theorem raw_contract {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:ConcreteData B hS fs L nodeAt e eh v vh init) :
    LayoutContract actualLongContract B (fullG fs) (cut nodeAt) (Rep (fullG fs) L nodeAt e eh v vh) init hS := by
  refine ⟨D.initial,fun _ _ h=>rep_cut h,fun _ _ h=>rep_live h,?_,?_,D.finish⟩
  · exact safe_dispatch_is_dispatch actualLongContract B (dispatch_of_cases B D.size D.goal D.cases)
  · intro s c y H Hc P
    exact packed_lift_cases B hS D.lifts H Hc P

theorem actual_full_reduction {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:ConcreteData B hS fs L nodeAt e eh v vh init)
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,GramInverse.det fs[p]! =Phi.one) :
    ∃ start, stateOf (fullG fs).rows.size init=some start ∧
      ((∃ t n,Segments.Path (FullAction (build (framesVector fs) (fun _=>none))) start t n ∧ t.terminal=1)↔solvable S) := by
  obtain ⟨start,hs,Hrel,Hgood⟩:=rep_initial_typed D.size D.enemyHeading D.supportHeading D.initial
  have Hsafe:∀ x k,Segments.Path (RawAction (fullG fs)) init x k→∀ d:HyperbolicBugma.FullState.Facing,
      ∃ ans,transition (fullG fs) x d.val=.ok ans:=by
    intro x k P d
    exact all_reachable_no_error actualLongContract B (dispatch_of_cases B D.size D.goal D.cases) D.initial P d.val d.isLt
  exact ⟨start,hs,(actual_input_win_iff fs hn hg ho Hrel Hgood Hsafe).symm.trans
    (actual_source_iff actualLongContract B (raw_contract B hS D))⟩

#print axioms actual_full_reduction
end HyperbolicBugma.ConcreteInputReduction
