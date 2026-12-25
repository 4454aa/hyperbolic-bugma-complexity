import DirectionalNoError
import LongNetworkCertified
import CrossNetworkCert
namespace HyperbolicBugma.ModuleNoError
open HyperbolicBugma.Game HyperbolicBugma.GuardGeometry HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns HyperbolicBugma.LongLock
open HyperbolicBugma.LongContextBridgeCert HyperbolicBugma.DirectionalNoError
open HyperbolicBugma.CrossingTransport HyperbolicBugma.Physical
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.GuardedScan
open HyperbolicBugma.GlobalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
attribute [local irreducible] longGeometry longRows cutPoses lockR19 lockFrames crossingGeometry crossR19 crossFrames

theorem result_ok {rel:State→State→Prop} {a b:Except String (Option State)}
    (H:RRel rel a b) (Ha:∃ x,a=.ok x) : ∃ y,b=.ok y := by
  obtain ⟨x,hx⟩:=Ha
  subst a
  cases b with
  | error e=>exact False.elim H
  | ok y=>exact ⟨y,rfl⟩

theorem long_context_no_error {A ts G r i rev s Root Cut}
    (ctx:ActualLockContext A ts G r i rev s Root Cut)
    {W:Option State} {k d:Nat} (hRun:Run G Root rev Cut W k)
    (hcu:W.any Cut=false) (hd:d<4)
    (hskip:(W.isNone && d==(if rev then 0 else 2))=false) :
    ∃ t,transition G (W.getD Root) d=.ok t := by
  let rel:=moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root
  have hbri:Bridge longGeometry G s Root rev LongLock.isCut Cut rel:=long_context_bridge ctx
  have hcert:CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut:=
    long_all_certified ctx.audit ctx.stock ctx.port ctx.root
  have hc:ReachCut longGeometry s rev LongLock.isCut Cut rel:=by
    intro w W k hw hm
    exact certifiedReachCut_some hcert (longRootLive ctx.stock ctx.port ctx.root) ctx.cut hw hm
  have hstatus:∀ s t,rel s t→s.status=t.status:=fun _ _ h=>moduleRel_status h
  obtain ⟨w,hlocal,hm⟩:=reflect_reachCut hc hstatus hbri hRun
  have hcl:w.any LongLock.isCut=false:=(hc hlocal hm).trans hcu
  have hsk:(w.isNone && d==(if rev then 0 else 2))=false:=by rw [isNone_rel hm];exact hskip
  exact result_ok (hbri hlocal hm hcl hd hsk)
    (action_no_error (hcert hlocal hcl hd hsk).1)

theorem cross_context_no_error {A ts G i rev s Root Cut}
    (ctx:ActualCrossContextSome A ts G i rev s Root Cut)
    {W:Option State} {k d:Nat} (hRun:Run G Root rev Cut W k)
    (hcu:W.any Cut=false) (hd:d<4)
    (hskip:(W.isNone && d==(if rev then 0 else 2))=false) :
    ∃ t,transition G (W.getD Root) d=.ok t := by
  let rel:=moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root
  have hbri:Bridge crossingGeometry G s Root rev CrossingTheorems.isCut Cut rel:=by
    obtain ⟨e,eh,v,vh,hsen,he,hv⟩:=ctx.sentinel
    have hcert : CertifiedActions allLocalDirections crossLocalSweeps crossR19 crossingGeometry s rev CrossingTheorems.isCut := by
      intro w k d hw hc hd hs
      exact crossShared_certified crossShared_verified ctx.port ctx.root hw hc hd hs
    intro w W k d hw hW hc hd hs
    exact sentinelFrameBridge_live_certified (Cut:=Cut) ctx.geom.injective ctx.relate
      (allDirectionMatchOff (cross_step_match19 ctx.geom ctx.rows)) (cross_sweep_contract19 ctx.geom ctx.sweep)
      ctx.size hcert (crossRootLive ctx.port ctx.root) hsen he hv hw hW hc hd hs
  have hcert:CertifiedActions allLocalDirections crossLocalSweeps crossR19 crossingGeometry s rev CrossingTheorems.isCut:=
    crossShared_certified crossShared_verified ctx.port ctx.root
  have hc:ReachCut crossingGeometry s rev CrossingTheorems.isCut Cut rel:=by
    intro w W k hw hm
    exact certifiedReachCut_some hcert (crossRootLive ctx.port ctx.root) ctx.cut hw hm
  have hstatus:∀ s t,rel s t→s.status=t.status:=fun _ _ h=>moduleRel_status h
  obtain ⟨w,hlocal,hm⟩:=reflect_reachCut hc hstatus hbri hRun
  have hcl:w.any CrossingTheorems.isCut=false:=(hc hlocal hm).trans hcu
  have hsk:(w.isNone && d==(if rev then 0 else 2))=false:=by rw [isNone_rel hm];exact hskip
  exact result_ok (hbri hlocal hm hcl hd hsk)
    (action_no_error (hcert hlocal hcl hd hsk).1)
end HyperbolicBugma.ModuleNoError
