import EndpointInputReduction
namespace HyperbolicBugma.EndpointReadyReduction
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

abbrev Ready := Game.State→Socket→(Nat→Stock)→Prop

/-- Completeness follows one selected carrier pose per source terminal.
Soundness still covers every arbitrary reachable pose through Rep. -/
structure ReadyLifts {S:Instance} {w:Nat} (B:Bandwidth S w) (G:Geometry) (R:Ready) : Prop where
  connector : ∀ {s:Game.State} {st:Nat→Stock} {a b:Socket},R s a st→
    clean actualLongContract ⟨loc B a,st⟩→Connector S a b→
    ∃ t n,R t b st∧Segments.Path (RawAction G) s t n
  hub : ∀ {s:Game.State} {st:Nat→Stock} {p:Port} {u v:Fin 4},R s (.hub p u) st→
    clean actualLongContract ⟨loc B (.hub p u),st⟩→validPort S p→
    ∃ t n,R t (.hub p v) st∧Segments.Path (RawAction G) s t n
  branch : ∀ {s:Game.State} {st:Nat→Stock} {p q:Port},R s (.device p) st→
    clean actualLongContract ⟨loc B (.device p),st⟩→branchEdge S p q→
    ∃ t n,R t (.device q) st∧Segments.Path (RawAction G) s t n
  lock : ∀ {s:Game.State} {st:Nat→Stock} {p:Port},R s (.device p) st→
    clean actualLongContract ⟨loc B (.device p),st⟩→isLock S p.block→
    allowed (actualLongContract.stockLabel (st p.block)) p.side.val→
    ∃ t n r,r∈cleanInventory ∧
      actualLongContract.stockLabel r=GadgetSource.flip (actualLongContract.stockLabel (st p.block)) p.side.val ∧
      R t (.device ⟨p.block,opposite p.side⟩) (changeStock st p.block r) ∧
      Segments.Path (RawAction G) s t n

theorem ready_step {S:Instance} {w:Nat} (B:Bandwidth S w) {G:Geometry}
    {R:Ready} (L:ReadyLifts B G R)
    {x y:ExpandedState} (P:Step S x y) {s:Game.State} {st:Nat→Stock}
    (H:R s x.pos st) (Hc:clean actualLongContract ⟨loc B x.pos,st⟩)
    (He:(fun i=>actualLongContract.stockLabel (st i))=x.labels) :
    ∃ t n st',R t y.pos st' ∧ clean actualLongContract ⟨loc B y.pos,st'⟩ ∧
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

theorem ready_reach {S:Instance} {w:Nat} (B:Bandwidth S w) {G:Geometry}
    {R:Ready} (L:ReadyLifts B G R)
    {x y:ExpandedState} (P:Reach (Step S) x y) {s:Game.State} {st:Nat→Stock}
    (H:R s x.pos st) (Hc:clean actualLongContract ⟨loc B x.pos,st⟩)
    (He:(fun i=>actualLongContract.stockLabel (st i))=x.labels) :
    ∃ t n st',R t y.pos st' ∧ clean actualLongContract ⟨loc B y.pos,st'⟩ ∧
      (fun i=>actualLongContract.stockLabel (st' i))=y.labels ∧ Segments.Path (RawAction G) s t n := by
  induction P with
  | refl=>exact ⟨s,0,st,H,Hc,He,.nil _⟩
  | snoc _ P ih=>
    obtain ⟨u,k,st',Hu,Hc',He',Hpath⟩:=ih
    obtain ⟨t,n,st'',Ht,Hc'',He'',Hpath'⟩:=ready_step B L P Hu Hc' He'
    exact ⟨t,k+n,st'',Ht,Hc'',He'',path_append Hpath Hpath'⟩

theorem ready_source_iff {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {g:Geometry} {cut:Game.State→Bool} {rep:RealFirstCompose.Rep Stock} {init:Game.State} {R:Ready}
    (Hinit:rep init (initialPhysical actualLongContract B))
    (Hready:R init .start (initialPhysical actualLongContract B).inventory)
    (Hcut:∀ s c,rep s c→cut s=true) (Hlive:∀ s c,rep s c→s.status=0)
    (D:SafeDispatch actualLongContract B g cut rep) (L:ReadyLifts B g R)
    (Hfinish:∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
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
    obtain ⟨t,n,st,Ht,Hc,He,Hpath⟩:=ready_reach B L P Hready hc he
    rw [hu] at Ht Hc
    obtain ⟨v,k,Hv,Hpath'⟩:=Hfinish Ht Hc
    exact ⟨v,n+k,path_append Hpath Hpath',Hv⟩


structure ReadyData {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    (fs:Array Frame) (L:Layout) (nodeAt:Nat→Nat→Option Node) (e eh v vh:Nat) (init:Game.State) (R:Ready) : Prop where
  size:L.size=(fullG fs).rows.size
  enemyHeading:eh<4
  supportHeading:vh<4
  initial:NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh init (initialPhysical actualLongContract B)
  ready:R init .start (initialPhysical actualLongContract B).inventory
  goal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG fs) (stationary L Stock.entities stocks e eh v vh) e eh v vh
  dispatch:SafeDispatch actualLongContract B (fullG fs) (cut nodeAt) (NetworkBoardRep.Rep (fullG fs) L nodeAt e eh v vh)
  lifts:ReadyLifts B (fullG fs) R
  finish:∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
    ∃ t n,t.status=1∧Segments.Path (RawAction (fullG fs)) s t n

theorem ready_data_raw {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {fs L nodeAt e eh v vh init R} (D:ReadyData B hS fs L nodeAt e eh v vh init R):
    (∃ t n,Segments.Path (RawAction (fullG fs)) init t n∧t.status=1)↔solvable S:=
  ready_source_iff B hS D.initial D.ready (fun _ _ h=>rep_cut h) (fun _ _ h=>rep_live h) D.dispatch D.lifts D.finish

#print axioms ready_source_iff
end HyperbolicBugma.EndpointReadyReduction
