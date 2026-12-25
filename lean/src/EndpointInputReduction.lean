import ConcreteInputReduction
import WireOwnedReach

namespace HyperbolicBugma.EndpointInputReduction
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
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.PackedStripSemantics HyperbolicBugma.Segments HyperbolicBugma.StripLayout

/-- Endpoint-only completeness. Ordinary wire interior poses need not
represent every zero-distance duplicate abstract vertex. -/
structure EndpointLifts {S:Instance} {w:Nat} (B:Bandwidth S w) (G:Geometry) (rep:RealFirstCompose.Rep Stock) : Prop where
  connector : ∀ {s:Game.State} {st:Nat→Stock} {a b:Socket},rep s ⟨loc B a,st⟩→
    clean actualLongContract ⟨loc B a,st⟩→Connector S a b→
    ∃ t n,rep t ⟨loc B b,st⟩∧Segments.Path (RawAction G) s t n
  hub : ∀ {s:Game.State} {st:Nat→Stock} {p:Port} {u v:Fin 4},rep s ⟨loc B (.hub p u),st⟩→
    clean actualLongContract ⟨loc B (.hub p u),st⟩→validPort S p→
    ∃ t n,rep t ⟨loc B (.hub p v),st⟩∧Segments.Path (RawAction G) s t n
  branch : ∀ {s:Game.State} {st:Nat→Stock} {p q:Port},rep s ⟨loc B (.device p),st⟩→
    clean actualLongContract ⟨loc B (.device p),st⟩→branchEdge S p q→
    ∃ t n,rep t ⟨loc B (.device q),st⟩∧Segments.Path (RawAction G) s t n
  lock : ∀ {s:Game.State} {st:Nat→Stock} {p:Port},rep s ⟨loc B (.device p),st⟩→
    clean actualLongContract ⟨loc B (.device p),st⟩→isLock S p.block→
    allowed (actualLongContract.stockLabel (st p.block)) p.side.val→
    ∃ t n r,r∈cleanInventory ∧
      actualLongContract.stockLabel r=GadgetSource.flip (actualLongContract.stockLabel (st p.block)) p.side.val ∧
      rep t ⟨loc B (.device ⟨p.block,opposite p.side⟩),changeStock st p.block r⟩ ∧
      Segments.Path (RawAction G) s t n

theorem endpoint_step {S:Instance} {w:Nat} (B:Bandwidth S w) {G:Geometry}
    {rep:RealFirstCompose.Rep Stock} (L:EndpointLifts B G rep)
    {x y:ExpandedState} (P:Step S x y) {s:Game.State} {st:Nat→Stock}
    (H:rep s ⟨loc B x.pos,st⟩) (Hc:clean actualLongContract ⟨loc B x.pos,st⟩)
    (He:(fun i=>actualLongContract.stockLabel (st i))=x.labels) :
    ∃ t n st',rep t ⟨loc B y.pos,st'⟩ ∧ clean actualLongContract ⟨loc B y.pos,st'⟩ ∧
      (fun i=>actualLongContract.stockLabel (st' i))=y.labels ∧ Segments.Path (RawAction G) s t n := by
  cases P with
  | wire a b bs hc =>
    obtain ⟨t,n,Ht,Hp⟩:=L.connector H Hc hc
    exact ⟨t,n,st,Ht,Hc,He,Hp⟩
  | hub p u v bs hp =>
    obtain ⟨t,n,Ht,Hp⟩:=L.hub H Hc hp
    exact ⟨t,n,st,Ht,Hc,He,Hp⟩
  | branch p q bs hb =>
    obtain ⟨t,n,Ht,Hp⟩:=L.branch H Hc hb
    exact ⟨t,n,st,Ht,Hc,He,Hp⟩
  | lock p bs hl ha =>
    have ha':allowed (actualLongContract.stockLabel (st p.block)) p.side.val:=by rw [congrFun He p.block]; exact ha
    obtain ⟨t,n,r,Hr,Hlabel,Ht,Hp⟩:=L.lock H Hc hl ha'
    refine ⟨t,n,changeStock st p.block r,Ht,update_clean actualLongContract Hc Hr,?_,Hp⟩
    rw [label_update,Hlabel,congrFun He p.block,He]

theorem endpoint_reach {S:Instance} {w:Nat} (B:Bandwidth S w) {G:Geometry}
    {rep:RealFirstCompose.Rep Stock} (L:EndpointLifts B G rep)
    {x y:ExpandedState} (P:Reach (Step S) x y) {s:Game.State} {st:Nat→Stock}
    (H:rep s ⟨loc B x.pos,st⟩) (Hc:clean actualLongContract ⟨loc B x.pos,st⟩)
    (He:(fun i=>actualLongContract.stockLabel (st i))=x.labels) :
    ∃ t n st',rep t ⟨loc B y.pos,st'⟩ ∧ clean actualLongContract ⟨loc B y.pos,st'⟩ ∧
      (fun i=>actualLongContract.stockLabel (st' i))=y.labels ∧ Segments.Path (RawAction G) s t n := by
  induction P with
  | refl=>exact ⟨s,0,st,H,Hc,He,.nil _⟩
  | snoc _ P ih=>
    obtain ⟨u,k,st',Hu,Hc',He',Hpath⟩:=ih
    obtain ⟨t,n,st'',Ht,Hc'',He'',Hpath'⟩:=endpoint_step B L P Hu Hc' He'
    exact ⟨t,k+n,st'',Ht,Hc'',He'',path_append Hpath Hpath'⟩

theorem endpoint_source_iff {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {g:Geometry} {cut:Game.State→Bool} {rep:RealFirstCompose.Rep Stock} {init:Game.State}
    (Hinit:rep init (initialPhysical actualLongContract B))
    (Hcut:∀ s c,rep s c→cut s=true) (Hlive:∀ s c,rep s c→s.status=0)
    (D:SafeDispatch actualLongContract B g cut rep) (L:EndpointLifts B g rep)
    (Hfinish:∀ {s c},rep s c→c.pos=loc B .goal→clean actualLongContract c→
      ∃ t n,t.status=1∧Segments.Path (RawAction g) s t n) :
    (∃ t n,Segments.Path (RawAction g) init t n∧t.status=1)↔solvable S := by
  constructor
  · rintro ⟨t,n,p,ht⟩
    have pp:=factor_at_cuts (winning_useful p ht) (show endCut cut t from Or.inr ht)
    obtain ⟨q,hq,hr⟩:=project_cut_visits actualLongContract B Hcut Hlive
      (safe_dispatch_is_dispatch actualLongContract B D) pp ht Hinit
    exact (physical_source_iff actualLongContract hS B).mp ⟨q,hq,hr⟩
  · intro h
    obtain ⟨u,hu,P⟩:=(expansion_iff hS).mpr h
    have hc:=initial_clean actualLongContract hS B
    have he:=congrArg Prod.snd (initial_project actualLongContract hS B)
    obtain ⟨t,n,st,Ht,Hc,He,Hpath⟩:=endpoint_reach B L P Hinit hc he
    obtain ⟨v,k,Hv,Hpath'⟩:=Hfinish Ht (by rw [hu]) Hc
    exact ⟨v,n+k,path_append Hpath Hpath',Hv⟩


structure EndpointData {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    (fs:Array Frame) (L:Layout) (nodeAt:Nat→Nat→Option Node) (e eh v vh:Nat) (init:Game.State) : Prop where
  size:L.size=(fullG fs).rows.size
  enemyHeading:eh<4
  supportHeading:vh<4
  initial:NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh init (initialPhysical actualLongContract B)
  goal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG fs) (stationary L Stock.entities stocks e eh v vh) e eh v vh
  cases:∀ s c d,NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh s c→d<4→LocalCase B (fullG fs) L nodeAt e eh v vh s c d
  lifts:EndpointLifts B (fullG fs) (NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh)
  finish:∀ {s c},NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh s c→c.pos=loc B .goal→clean actualLongContract c→
    ∃ t n,t.status=1∧Segments.Path (RawAction (fullG fs)) s t n

theorem actual_endpoint_reduction {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init} (D:EndpointData B hS fs L nodeAt e eh v vh init)
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,GramInverse.det fs[p]! =Phi.one) :
    ∃ start, stateOf (fullG fs).rows.size init=some start ∧
      ((∃ t n,Segments.Path (FullAction (build (framesVector fs) (fun _=>none))) start t n ∧ t.terminal=1)↔solvable S) := by
  obtain ⟨start,hs,Hrel,Hgood⟩:=rep_initial_typed D.size D.enemyHeading D.supportHeading D.initial
  let Ds:=dispatch_of_cases B D.size D.goal D.cases
  have Hsafe:∀ x k,Segments.Path (RawAction (fullG fs)) init x k→∀ d:HyperbolicBugma.FullState.Facing,
      ∃ ans,transition (fullG fs) x d.val=.ok ans:=by
    intro x k P d
    exact all_reachable_no_error actualLongContract B Ds D.initial P d.val d.isLt
  exact ⟨start,hs,(actual_input_win_iff fs hn hg ho Hrel Hgood Hsafe).symm.trans
    (endpoint_source_iff B hS D.initial (fun _ _ h=>rep_cut h) (fun _ _ h=>rep_live h) Ds D.lifts D.finish)⟩

#print axioms actual_endpoint_reduction
#print axioms endpoint_source_iff
end HyperbolicBugma.EndpointInputReduction
