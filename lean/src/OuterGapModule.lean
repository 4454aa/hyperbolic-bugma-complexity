import EndpointInputReduction

namespace HyperbolicBugma.OuterGapModule
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock

/-- Exterior short uncovered tails are independent first-return modules.
They do not need to be labeled cuts inside the protected R19 region.
The initial excluded direction is chosen opposite to the inward module. -/
structure GapInvariant {S:Instance} {w:Nat} (B:Bandwidth S w) (g:Geometry)
    (cut:Game.State→Bool) (rep:RealFirstCompose.Rep Stock) (root:Game.State) (c:Config Stock)
    (rev:Bool) (I:Game.State→Prop) : Prop where
  initial:∀ d<4,d≠(if rev then 0 else 2)→
    ∃ res,transition g root d=.ok res ∧ ∀ t,res=some t→t.status≠1 ∧ (t.status=0→I t)
  step:∀ s,I s→cut s=false→∀ d<4,
    ∃ res,transition g s d=.ok res ∧ ∀ t,res=some t→t.status≠1 ∧ (t.status=0→I t)
  exit:∀ t,I t→cut t=true→∃ c',rep t c'∧Reach (PhysicalStep actualLongContract B) c c'

theorem gap_induction {S:Instance} {w:Nat} (B:Bandwidth S w) {g:Geometry}
    {cut rep root c rev I} (H:GapInvariant B g cut rep root c rev I)
    {v n} (P:ModuleRun g root rev cut v n) : ∀ s,v=some s→I s := by
  induction P with
  | nil=>simp
  | @snoc v n d t P hcu hd hskip he ht ih=>
    intro s hs
    have hst:s=t:=(Option.some.inj hs).symm
    subst s
    cases v with
    | none=>
      have hd':d≠(if rev then 0 else 2):=by simpa using hskip
      obtain ⟨res,Hres,Hnext⟩:=H.initial d hd hd'
      have h:res=some t:=Except.ok.inj (Hres.symm.trans he)
      exact (Hnext t h).2 ht
    | some u=>
      have hu:=ih u rfl
      have hcu':cut u=false:=hcu
      obtain ⟨res,Hres,Hnext⟩:=H.step u hu hcu' d hd
      have h:res=some t:=Except.ok.inj (Hres.symm.trans he)
      exact (Hnext t h).2 ht

theorem gap_safe_module {S:Instance} {w:Nat} (B:Bandwidth S w) {g:Geometry}
    {cut rep root c rev I} (H:GapInvariant B g cut rep root c rev I) :
    SafeModule actualLongContract B g cut rep root c rev := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v n d t P hcu hd hskip he
    cases v with
    | none=>
      have hd':d≠(if rev then 0 else 2):=by simpa using hskip
      obtain ⟨res,Hres,Hnext⟩:=H.initial d hd hd'
      exact (Hnext t (Except.ok.inj (Hres.symm.trans he))).1
    | some u=>
      obtain ⟨res,Hres,Hnext⟩:=H.step u (gap_induction B H P u rfl) hcu d hd
      exact (Hnext t (Except.ok.inj (Hres.symm.trans he))).1
  · intro t n P hcu
    exact H.exit t (gap_induction B H P t rfl) hcu
  · intro v n d P hcu hd hskip
    cases v with
    | none=>
      have hd':d≠(if rev then 0 else 2):=by simpa using hskip
      obtain ⟨res,Hres,_⟩:=H.initial d hd hd'
      exact ⟨res,Hres⟩
    | some u=>
      obtain ⟨res,Hres,_⟩:=H.step u (gap_induction B H P u rfl) hcu d hd
      exact ⟨res,Hres⟩

#print axioms gap_safe_module
end HyperbolicBugma.OuterGapModule
