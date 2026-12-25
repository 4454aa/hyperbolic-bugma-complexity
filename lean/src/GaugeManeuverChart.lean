import CenteredTransport
import ManeuverWordsLift
import GaugeChoice
import GaugeStepMap
import GaugeSweepBase
import AtlasReciprocal
import ProtectedLookup
import MirrorRotationAlgebra
namespace HyperbolicBugma.GaugeManeuverChart
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.HaloTransport HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PushFrame HyperbolicBugma.EmptyFastBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

/-- An ordinary wide wire chart needs only containment of its valid
transformed centers, not exact absence of other open cells or identical
per-cell gauge choices. -/
structure GaugeEmbedding (F:Frame) (fs ts:Array Frame) : Prop where
  gramF:gramValid F=true
  detF:det F=Phi.one
  sourceUnique:(fs.toList.map Frame.c0).Nodup
  targetUnique:(ts.toList.map Frame.c0).Nodup
  sourceGram:∀ i<fs.size,gramValid fs[i]! = true
  targetGram:∀ i<ts.size,gramValid ts[i]! = true
  sourceDet:∀ i<fs.size,det fs[i]! = Phi.one
  targetDet:∀ i<ts.size,det ts[i]! = Phi.one
  contained:∀ i<fs.size,shift F fs[i]!.c0∈ts.toList.map Frame.c0

def mapIndex (F:Frame) (fs ts:Array Frame) := reindex fs ts (shift F)
def mapGauge (F:Frame) (fs ts:Array Frame) (i:Nat) :=
  chooseGauge (compose F fs[i]!) ts[mapIndex F fs ts i]! false
def mapOffset (F:Frame) (fs ts:Array Frame) (i:Nat) := rotationOffset (mapGauge F fs ts i) false

theorem chart_index {F fs ts} (E:GaugeEmbedding F fs ts) {i:Nat} (hi:i<fs.size) :
    (fromFrames ts).index.get? (shift F fs[i]!.c0)=some (mapIndex F fs ts i) := by
  have H:((fromFrames ts).index.get? (shift F fs[i]!.c0)).isSome=true:=(fromFrames_index _ _).mpr (E.contained i hi)
  obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp H
  unfold mapIndex reindex
  rw [if_pos hi,hj]
  rfl

theorem chart_frame {F fs ts} (E:GaugeEmbedding F fs ts) {i:Nat} (hi:i<fs.size) :
    mapIndex F fs ts i<ts.size ∧ ts[mapIndex F fs ts i]!.c0=shift F fs[i]!.c0 ∧
    ts[mapIndex F fs ts i]! = (compose (compose F fs[i]!) (dihedralFrame (mapGauge F fs ts i) false)) := by
  have H:=indexed_center (chart_index E hi)
  have hg:=compose_gram F fs[i]! E.gramF (E.sourceGram i hi)
  have hd:det (compose F fs[i]!)=Phi.one:=by rw [det_mul,E.detF,E.sourceDet i hi];decide
  obtain ⟨j,hj⟩:=same_center_rotation (compose F fs[i]!) ts[mapIndex F fs ts i]! hg (E.targetGram _ H.1) H.2.1.symm hd (E.targetDet _ H.1)
  exact ⟨H.1,H.2.1,chooseGauge_correct _ _ false ⟨j,hj⟩⟩

theorem chart_inj {F fs ts} (E:GaugeEmbedding F fs ts) : ∀ i j,mapIndex F fs ts i=mapIndex F fs ts j→i=j :=
  reindex_injective E.sourceUnique (fun _ _ h=>HyperbolicBugma.CenteredBalls.shift_inj_frame F E.gramF h)

theorem chart_step {F fs ts} (E:GaugeEmbedding F fs ts) {p d q h:Nat}
    (H:step (fullG fs) p d=some (q,h)) :
    step (fullG ts) (mapIndex F fs ts p) (heading (mapOffset F fs ts) p d)=
      some (mapIndex F fs ts q,heading (mapOffset F fs ts) q h) := by
  obtain ⟨hp,hd,hq,hh,hlink,hc⟩:=full_step_semantics H
  have Hback: (neighborsOf fs[q]!)[(h+2)%4]! = fs[p]!.c0:=by
    obtain ⟨x,hx⟩:=atlas_reciprocal E.sourceUnique E.sourceGram E.sourceDet ((full_step fs p d).symm.trans H)
    have hi:=(atlas_step_semantics hx).2.2.2.2.1
    exact (indexed_center hi).2.1.symm
  have hpF:=chart_frame E hp
  have hqF:=chart_frame E hq
  have Hneighbor:(neighborsOf fs[p]!)[d]! = fs[q]!.c0:=(indexed_center hlink).2.1.symm
  have Hidx:(fromFrames ts).index.get? (shift F ((neighborsOf fs[p]!)[d]!))=some (mapIndex F fs ts q):=by
    rw [Hneighbor];exact chart_index E hq
  have Hsrc:heading (mapOffset F fs ts) p d=inverseGauge (mapGauge F fs ts p) false d:=by
    rw [inverseGauge_factor _ _ hd];rfl
  have Hdst:heading (mapOffset F fs ts) q h=inverseGauge (mapGauge F fs ts q) false h:=by
    rw [inverseGauge_factor _ _ hh];rfl
  rw [Hsrc,Hdst]
  exact gauge_atlas_step_some (fs:=fs) (ts:=ts) (p:=p) (q:=q) (h:=h)
    (j:=mapGauge F fs ts p) (k:=mapGauge F fs ts q) (rev:=false) (fullG ts).sweep
    hpF.1 hd hh hpF.2.2 hqF.2.2 Hidx hpF.2.1 Hback (E.targetGram _ hqF.1)

end HyperbolicBugma.GaugeManeuverChart
