import RestrictedPathBridge
import GlobalNoError
import LongNetworkCertified

namespace HyperbolicBugma.ActualTypedReduction
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
open HyperbolicBugma.FullState (State Facing)
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedStateRel HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Physical
open HyperbolicBugma.GlobalNoError HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock
open HyperbolicBugma.LongNetworkCert HyperbolicBugma.CrossNetworkCert HyperbolicBugma.ModuleNoError
open HyperbolicBugma.ModuleRunBridge HyperbolicBugma.GuardGeometry

/-- An actual long module certificate now has exact exception-freedom,
in addition to the previously proved no-win and first-return properties. -/
theorem long_safe_module {S:Instance} {w:Nat} (B:Bandwidth S w)
    {g:Geometry} {cut:Game.State→Bool} {rep:Rep Stock}
    {root:Game.State} {c:Config Stock} {rev:Bool}
    {A ts r i s}
    (ctx:ActualLockContext A ts g r i rev s root cut)
    (M:ModuleCert actualLongContract B g cut rep root c rev) :
    SafeModule actualLongContract B g cut rep root c rev :=
  ⟨M,fun hRun hcu hd hskip=>long_context_no_error ctx (to_run hRun) hcu hd hskip⟩

theorem cross_safe_module {S:Instance} {w:Nat} (B:Bandwidth S w)
    {g:Geometry} {cut:Game.State→Bool} {rep:Rep Stock}
    {root:Game.State} {c:Config Stock} {rev:Bool}
    {A ts i s}
    (ctx:ActualCrossContextSome A ts g i rev s root cut)
    (M:ModuleCert actualLongContract B g cut rep root c rev) :
    SafeModule actualLongContract B g cut rep root c rev :=
  ⟨M,fun hRun hcu hd hskip=>cross_context_no_error ctx (to_run hRun) hcu hd hskip⟩

/-- Direct complete path-level equivalence from a finite, actual frame
atlas with the concrete local-dispatch and initial/lift/goal contracts.
The no-error property follows from the local dispatch certificate. -/
theorem actual_typed_source_iff {S:Instance} {w:Nat} (B:Bandwidth S w)
    {fs:Array Frame} {cut:Game.State→Bool} {rep:Rep Stock} {init:Game.State} {hS:Valid S}
    (L:LayoutContract actualLongContract B (fullG fs) cut rep init hS)
    (D:SafeDispatch actualLongContract B (fullG fs) cut rep)
    {start:HyperbolicBugma.FullState.State (fullG fs).rows.size}
    (H:Rel init start) (Hgood:goodState (fullG fs).rows.size init) :
    (∃ t n,Segments.Path (FullAction (adaptGeometry (fullG fs))) start t n∧t.terminal=1)↔solvable S := by
  have Hsafe:∀ x k,Segments.Path (RawAction (fullG fs)) init x k→∀ d:Facing,∃ ans,transition (fullG fs) x d.val=.ok ans:=by
    intro x k P d
    exact all_reachable_no_error actualLongContract B D L.initial P d.val d.isLt
  exact (win_iff (full_step_safe fs) (full_sweep_safe fs) H Hgood Hsafe).symm.trans
    (actual_source_iff actualLongContract B L)

#print axioms actual_typed_source_iff
end HyperbolicBugma.ActualTypedReduction
