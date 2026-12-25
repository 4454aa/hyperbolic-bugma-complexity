import ActualTypedReduction
import ConcreteDispatch
import LongCleanLabels
namespace HyperbolicBugma.ConcreteLift
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
open HyperbolicBugma.LongLock HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.PackedStripSemantics HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripRoutes HyperbolicBugma.StripLayout

/-- Pure transport operations, including the empty device/hub room:
they do not depend on the stock and never alter it. -/
inductive Neutral {S:Instance} {w:Nat} (B:Bandwidth S w) : Node→Node→Prop where
  | wire (i:PackedWire B) (a b:Node) : Move i.val a b→Neutral B a b
  | hub (p:Port) (u v:Fin 4) : validPort S p→Neutral B (loc B (.hub p u)) (loc B (.hub p v))
  | branch (p q:Port) : branchEdge S p q→Neutral B (loc B (.device p)) (loc B (.device q))

/-- The only geometric completeness ingredients: neutral transport
with unchanged inventory, and the clean permitted long lock crossing
with precisely the updated visible label (hidden stock may differ). -/
structure LiftCases {S:Instance} {w:Nat} (B:Bandwidth S w) (G:Geometry) (rep:Rep Stock) : Prop where
  neutral : ∀ {s:State} {c:Config Stock} {z:Node},rep s c→clean actualLongContract c→Neutral B c.pos z→
    ∃ t n,rep t ⟨z,c.inventory⟩∧Segments.Path (RawAction G) s t n
  lock : ∀ {s:State} {st:Nat→Stock} {p:Port},rep s ⟨loc B (.device p),st⟩→
    clean actualLongContract ⟨loc B (.device p),st⟩→isLock S p.block→
    allowed (actualLongContract.stockLabel (st p.block)) p.side.val→
    ∃ t n r,r∈cleanInventory ∧
      actualLongContract.stockLabel r=GadgetSource.flip (actualLongContract.stockLabel (st p.block)) p.side.val ∧
      rep t ⟨loc B (.device ⟨p.block,opposite p.side⟩),changeStock st p.block r⟩ ∧
      Segments.Path (RawAction G) s t n

theorem physical_lift_cases {S:Instance} {w:Nat} (B:Bandwidth S w) {G:Geometry} {rep:Rep Stock}
    (L:LiftCases B G rep) {s:State} {c t:Config Stock} (H:rep s c) (Hc:clean actualLongContract c)
    (P:PhysicalStep actualLongContract B c t) :
    ∃ u c' n,rep u c'∧clean actualLongContract c'∧StripStockCore.project actualLongContract c'=StripStockCore.project actualLongContract t∧
      Segments.Path (RawAction G) s u n := by
  cases P with
  | wire i a b st h=>
    obtain ⟨u,n,Hu,Hp⟩:=L.neutral H Hc (.wire i a b h)
    exact ⟨u,⟨b,st⟩,n,Hu,Hc,rfl,Hp⟩
  | hub p u v st h=>
    obtain ⟨x,n,Hx,Hp⟩:=L.neutral H Hc (.hub p u v h)
    exact ⟨x,⟨loc B (.hub p v),st⟩,n,Hx,Hc,rfl,Hp⟩
  | branch p q st h=>
    obtain ⟨x,n,Hx,Hp⟩:=L.neutral H Hc (.branch p q h)
    exact ⟨x,⟨loc B (.device q),st⟩,n,Hx,Hc,rfl,Hp⟩
  | enter p j r st Hlock Hvisit=>
    have Hw:=clean_well actualLongContract Hc
    obtain ⟨hr,hl⟩:=actualLongContract.visit_sound (Hw p.block) p.side.isLt Hvisit
    rcases hl with ⟨hside,hlabel⟩|⟨hside,hallow,hlabel⟩
    · have he:j=p.side:=Fin.ext hside
      subst j
      have hstock:=label_same actualLongContract st hlabel
      refine ⟨s,⟨loc B (.device p),st⟩,0,H,Hc,?_,.nil _⟩
      cases p
      simp only [StripStockCore.project, hstock]
    · have he:j=opposite p.side:=Fin.ext (hside.trans (opposite_code _).symm)
      subst j
      obtain ⟨u,n,r',Hclean,Hlabel,Hrep,Hpath⟩:=L.lock H Hc Hlock hallow
      have hnew:clean actualLongContract ⟨loc B (.device ⟨p.block,opposite p.side⟩),changeStock st p.block r'⟩:=
        update_clean actualLongContract Hc Hclean
      refine ⟨u,_,n,Hrep,hnew,?_,Hpath⟩
      unfold StripStockCore.project
      simp only [label_update,Hlabel,hlabel]

theorem packed_lift_cases {S:Instance} {w:Nat} (B:Bandwidth S w) (hS:Valid S)
    {G:Geometry} {rep:Rep Stock} (L:LiftCases B G rep)
    {s:State} {c:Config Stock} {y:Node×(Nat→Nat×Nat)} (H:rep s c) (Hc:clean actualLongContract c)
    (P:PackedActual hS B (StripStockCore.project actualLongContract c) y) :
    ∃ t c' n,rep t c'∧clean actualLongContract c'∧StripStockCore.project actualLongContract c'=y∧Segments.Path (RawAction G) s t n := by
  obtain ⟨x,hcx,hpx,hphysical⟩:=packed_action_lift actualLongContract hS B P Hc rfl
  obtain ⟨u,c',n,hu,hc',hp,Hpath⟩:=physical_lift_cases B L H Hc hphysical
  exact ⟨u,c',n,hu,hc',hp.trans hpx,Hpath⟩
end HyperbolicBugma.ConcreteLift
