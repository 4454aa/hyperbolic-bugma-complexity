import LongPayloadExact
import LongReachCutSome
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement HyperbolicBugma.LongLock
open HyperbolicBugma.LongLockLogic
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses

/-- Both directions of the real protected long-lock execution, with
the returned exact stock read from the actual target state. -/
structure ActualLockContext (A : ChartMove) (ts : Array Frame) (G : Geometry)
    (r : Stock) (i : Nat) (rev : Bool) (s Root : State) (Cut : State→Bool) : Prop where
  geom : ProtectedEmbed A lockFrames ts lockQ19
  rows : G.rows=(fromFrames ts).rows
  sweep : ∀ p d h k,k=1∨k=2 →
      G.sweep p d h k=some (contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h)
  stock : r∈inventory
  port : i<4
  root : rootState r i rev=some s
  relate : related (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s Root
  size : longGeometry.rows.size≤G.rows.size
  audit : ∀ b,b<4→longSharedBatchAudit b=true
  sentinel : ∃ e eh v vh, Sentinel G Root e eh v vh ∧
    ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) e ∧
    ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) v
  cut : ∀ s t,lockR19 s.player=true→related (fun q=>lockR19 q=true)
       (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→LongLock.isCut s=Cut t

theorem ActualLockContext.runs {A ts G r i rev s Root Cut}
    (ctx : ActualLockContext A ts G r i rev s Root Cut) :
    (∀ {u k},Run longGeometry s rev LongLock.isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run longGeometry s rev LongLock.isCut (some u) k ∧ moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u t) := by
  obtain ⟨e,eh,v,vh,hsen,he,hv⟩:=ctx.sentinel
  exact long_actual_reachCut_some ctx.geom ctx.rows ctx.sweep ctx.stock ctx.port ctx.root
    ctx.relate ctx.size ctx.audit hsen he hv ctx.cut

/-- On every real first return to a cut, the logical lock rule is forced,
and the exact new physical stock and carrier reconstruct every local
cell of the target. This includes arbitrary repetitions and same-port
returns, not merely the clean witness. -/
theorem actual_lock_visit_sound {A ts G r i rev s Root Cut}
    (ctx : ActualLockContext A ts G r i rev s Root Cut)
    {T : State} {k : Nat} (hRun : Run G Root rev Cut (some T) k)
    (hCut : Cut T=true) :
    ∃ u j t v vh,
      Run longGeometry s rev LongLock.isCut (some u) k ∧
      cutIndexLong u=some j ∧ returnedStock r i j u=some t ∧
      t∈inventory ∧
      ((j=i ∧ label t=label r)∨(j=i^^^2 ∧ allowed (label r) i ∧ label t=flip (label r) i)) ∧
      moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u T ∧
      step longGeometry u.player u.cells[u.player]!.h=some (v,vh) ∧
      (∀ q,lockR19 q=true→T.cells[ProtectedEmbed.slot A lockFrames ts q]! =
          mapEntity (fun _=>0) q (objectCell (returnPayload u t v vh) q)) := by
  obtain ⟨u,hlocal,hm⟩:=ctx.runs.2 hRun
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut := by
    intro w m d hw hc hd hskip
    exact long_all_certified ctx.audit ctx.stock ctx.port ctx.root hw hc hd hskip
  have hlive:=sourceRun_live_certified hcert (longRootLive ctx.stock ctx.port ctx.root) hlocal
  have hp:=sourceRun_some_playerRegion hcert (longRootLive ctx.stock ctx.port ctx.root) hlocal
  have hcut : LongLock.isCut u=true := (ctx.cut u T hp hm.1).trans hCut
  have hidx : (cutIndexLong u).isSome=true := hcut
  obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp hidx
  obtain ⟨_,t,he,ht⟩:=long_lock_return ctx.stock ctx.port ctx.root hlocal hj
  obtain ⟨v,vh,hs,hpayload⟩:=returned_chart_payload he hlive hm.1
  exact ⟨u,j,t,v,vh,hlocal,hj,he,ht,return_label he,hm,hs,hpayload⟩

/-- If the ideal lock permits crossing, the exact clean witness lifts to
the real board with all remote stock unchanged. -/
theorem actual_lock_visit_complete {A ts G r i s Root Cut}
    (ctx : ActualLockContext A ts G r i false s Root Cut)
    (hc : r∈cleanInventory) (ha : allowed (label r) i) :
    ∃ T u k j t,
      Run G Root false Cut (some T) k ∧ Cut T=true ∧
      Run longGeometry s false LongLock.isCut (some u) k ∧
      cutIndexLong u=some j ∧ j=i^^^2 ∧ returnedStock r i j u=some t ∧
      t∈cleanInventory ∧ label t=flip (label r) i ∧
      moduleRel lockR19 (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) Root u T := by
  obtain ⟨u,k,hlocal,j,t,hj,hne,_,he,ht⟩:=
    long_lock_witness ctx.stock ctx.port hc ((legal_iff r i).mpr ha) ctx.root
  have hlogic:=return_label he
  rcases hlogic with hbad|hgood
  · exact False.elim (hne hbad.1)
  obtain ⟨T,hglobal,hm⟩:=ctx.runs.1 hlocal
  have hcert : CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s false LongLock.isCut := by
    intro w m d hw hcut hd hskip
    exact long_all_certified ctx.audit ctx.stock ctx.port ctx.root hw hcut hd hskip
  have hp:=sourceRun_some_playerRegion hcert (longRootLive ctx.stock ctx.port ctx.root) hlocal
  have hcut : LongLock.isCut u=true := by simp [LongLock.isCut,hj]
  exact ⟨T,u,k,j,t,hglobal,(ctx.cut u T hp hm.1).symm.trans hcut,hlocal,hj,hgood.1,he,ht,hgood.2.2,hm⟩
end HyperbolicBugma.GuardGeometry
