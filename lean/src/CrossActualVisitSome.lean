import CrossReachCutSome
import CrossSharedVerified
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.DamageFrame HyperbolicBugma.FrameRuns
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.CrossingTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

structure ActualCrossContextSome (A : ChartMove) (ts : Array Frame) (G : Geometry)
    (i : Nat) (rev : Bool) (s Root : State) (Cut : State→Bool) : Prop where
  geom : ProtectedEmbed A crossFrames ts crossQ19
  rows : G.rows=(fromFrames ts).rows
  sweep : ∀ p d h,G.sweep p d h 1=some (LongLock.contacts (fromFrames ts).rows events1 p d h)
  port : i<4
  root : initial i rev=some s
  relate : related (fun q=>crossR19 q=true) (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s Root
  size : crossingGeometry.rows.size≤G.rows.size
  sentinel : ∃ e eh v vh,Sentinel G Root e eh v vh ∧
     ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) e ∧
     ¬imageRegion crossR19 (ProtectedEmbed.slot A crossFrames ts) v
  cut : ∀ s t,crossR19 s.player=true→related (fun q=>crossR19 q=true)
      (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) s t→CrossingTheorems.isCut s=Cut t

theorem ActualCrossContextSome.runs {A ts G i rev s Root Cut}
    (ctx : ActualCrossContextSome A ts G i rev s Root Cut) :
    (∀ {u k},Run crossingGeometry s rev isCut (some u) k→
      ∃ t,Run G Root rev Cut (some t) k ∧ moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) ∧
    (∀ {t k},Run G Root rev Cut (some t) k→
      ∃ u,Run crossingGeometry s rev isCut (some u) k ∧ moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u t) := by
  obtain ⟨e,eh,v,vh,hsen,he,hv⟩:=ctx.sentinel
  exact cross_actual_reachCut_some ctx.geom ctx.rows ctx.sweep ctx.port ctx.root ctx.relate ctx.size hsen he hv ctx.cut

theorem checkLive_exact_some {g : Geometry} {s : State} {p h: Nat}
    (hc : checkLive g s p h=true) : mkState g p h=some s := by
  unfold checkLive at hc
  cases he:mkState g p h with
  | none=>simp [he] at hc
  | some t=>
    simp only [he,decide_eq_true_eq] at hc
    subst t
    rfl

/-- Every real crossing return is either the same port or, from an
inward carrier, the exactly opposite port. The local state is exactly
the two-cell carrier with no stock other than the remote sentinel. -/
theorem actual_cross_visit_sound_some {A ts G i rev s Root Cut}
    (ctx : ActualCrossContextSome A ts G i rev s Root Cut)
    {T : State} {k : Nat} (hRun : Run G Root rev Cut (some T) k)
    (hCut : Cut T=true) :
    ∃ u j,
      Run crossingGeometry s rev isCut (some u) k ∧
      exitIndex u=some j ∧
      mkState crossingGeometry u.player u.cells[u.player]!.h=some u ∧
      (u.cells[u.player]!.h+4-normalCutPoses[j]!.2)%2=0 ∧
      (j=i∨(rev=false∧j=(i+2)%4)) ∧
      moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u T := by
  obtain ⟨u,hlocal,hm⟩:=ctx.runs.2 hRun
  have hp:=sourceRun_some_playerRegion (crossShared_certified crossShared_verified ctx.port ctx.root) (crossRootLive ctx.port ctx.root) hlocal
  have hc : (exitIndex u).isSome=true := (ctx.cut u T hp hm.1).trans hCut
  obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp hc
  obtain ⟨hlive,hpar,hpos⟩:=crossing_return ctx.port ctx.root hlocal hj
  exact ⟨u,j,hlocal,hj,checkLive_exact_some hlive,hpar,hpos,hm⟩

theorem actual_cross_visit_complete_some {A ts G i s Root Cut}
    (ctx : ActualCrossContextSome A ts G i false s Root Cut) :
    ∃ T u k,Run G Root false Cut (some T) k ∧ Cut T=true ∧
      Run crossingGeometry s false isCut (some u) k ∧ exitIndex u=some ((i+2)%4) ∧
      u.cells[u.player]!.h=normalCutPoses[(i+2)%4]!.2 ∧
      moduleRel crossR19 (ProtectedEmbed.slot A crossFrames ts) (fun _=>0) Root u T := by
  obtain ⟨u,k,hj,hh,hlocal⟩:=crossing_witness ctx.port ctx.root
  obtain ⟨T,hglobal,hm⟩:=ctx.runs.1 hlocal
  have hp:=sourceRun_some_playerRegion (crossShared_certified crossShared_verified ctx.port ctx.root) (crossRootLive ctx.port ctx.root) hlocal
  have hcut : isCut u=true := by simp [isCut,hj]
  exact ⟨T,u,k,hglobal,(ctx.cut u T hp hm.1).symm.trans hcut,hlocal,hj,hh,hm⟩
end HyperbolicBugma.GuardGeometry
