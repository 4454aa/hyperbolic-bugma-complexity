import EndpointInputReduction
import ActualPackedAtlas

namespace HyperbolicBugma.PlainSiteLabels
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedWireList

theorem same_block_descriptor {S:Instance} {w:Nat} (B:Bandwidth S w) {a b:Socket}
    (ha:a.valid S) (hb:b.valid S) (he:(socketPort B a).block=(socketPort B b).block) :
    (collapse S a).block=(collapse S b).block ∧ slotOffset a=slotOffset b := by
  have h₁:=slotOffset_lt a
  have h₂:=slotOffset_lt b
  change 7*B.rank (reprPort (collapse S a))+slotOffset a=7*B.rank (reprPort (collapse S b))+slotOffset b at he
  have hr:B.rank (reprPort (collapse S a))=B.rank (reprPort (collapse S b)):=by omega
  have hf:slotOffset a=slotOffset b:=by omega
  have hp:=B.injective (repr_valid (collapse_valid ha)) (repr_valid (collapse_valid hb)) hr
  exact ⟨by simpa [reprPort] using congrArg Port.block hp,hf⟩

theorem plain_device_nonlock {S:Instance} {w:Nat} (B:Bandwidth S w) {p:Port} (hp:validPort S p)
    (hn:lockSiteB B (socketSite B (.device p))=false) : ¬isLock S p.block := by
  intro ⟨a,ha⟩
  have hm:p∈ports S:=ports_spec.mpr hp
  have htrue:lockSiteB B (socketSite B (.device p))=true:=by
    unfold lockSiteB
    apply List.any_eq_true.mpr
    exact ⟨p,hm,by simp [ha]⟩
  rw [htrue] at hn
  contradiction

/-- All valid terminals at the same plain macro room are freely connected
in the exact abstract network. Different lock ports are never merged. -/
theorem plain_site_reach {S:Instance} {w:Nat} (B:Bandwidth S w) {a b:Socket}
    (ha:a.valid S) (hb:b.valid S) (he:socketSite B a=socketSite B b)
    (hn:lockSiteB B (socketSite B a)=false) (st:Nat→Stock):
    Reach (PhysicalStep actualLongContract B) ⟨loc B a,st⟩ ⟨loc B b,st⟩ := by
  have hblock:(socketPort B a).block=(socketPort B b).block:=by
    have hh:=congrArg Prod.fst he
    change 6*(socketPort B a).block+2=6*(socketPort B b).block+2 at hh
    omega
  obtain ⟨hc,hf⟩:=same_block_descriptor B ha hb hblock
  cases a <;> cases b <;> simp only [slotOffset,collapse] at hf hc
  case device.device p q =>
    have hnl:=plain_device_nonlock B ha hn
    obtain ⟨hb1,hb2⟩:isBranch S p.block ∧ p.side.val<3:=ha.resolve_left hnl
    have hnlq:¬isLock S q.block:=by simpa [←hc] using hnl
    have hq:=hb.resolve_left hnlq
    exact .snoc (.refl _) (.branch p q st ⟨hb1,hc,hb2,hq.2⟩)
  case hub.hub p u q v =>
    have hside:p.side=q.side:=Fin.ext (by omega)
    have heq:p=q:=by cases p; cases q; simp_all
    subst q
    exact .snoc (.refl _) (.hub p u v st ha)
  all_goals try exact .refl _
  all_goals first | contradiction | omega

#print axioms plain_site_reach
end HyperbolicBugma.PlainSiteLabels
