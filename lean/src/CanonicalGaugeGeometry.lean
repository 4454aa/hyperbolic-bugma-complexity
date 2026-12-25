import GaugeManeuverChart
import ActualInputWinning
import InputResolve
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.Periodic
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.GaugeManeuverChart
open HyperbolicBugma.HaloTransport HyperbolicBugma.PushFrame HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem origin_shift (v:Vec) : shift origin v=v := by
  change shift unitFrame v=v
  exact shift_unit v

structure SameCenters (fs ts : Array Frame) : Prop where
  size:fs.size=ts.size
  uniqueSource:(fs.toList.map Frame.c0).Nodup
  uniqueTarget:(ts.toList.map Frame.c0).Nodup
  sourceGram:∀ i<fs.size,gramValid fs[i]! = true
  targetGram:∀ i<ts.size,gramValid ts[i]! = true
  sourceDet:∀ i<fs.size,det fs[i]! = Phi.one
  targetDet:∀ i<ts.size,det ts[i]! = Phi.one
  center:∀ i<fs.size,fs[i]!.c0=ts[i]!.c0

theorem embedding {fs ts : Array Frame} (H:SameCenters fs ts) :
    GaugeEmbedding origin fs ts := by
  refine ⟨by decide,by decide,H.uniqueSource,H.uniqueTarget,H.sourceGram,H.targetGram,H.sourceDet,H.targetDet,?_⟩
  intro i hi
  have ht:i<ts.size:=by simpa [←H.size] using hi
  rw [origin_shift,H.center i hi]
  exact List.mem_map.mpr ⟨ts[i]!,by rw [getElem!_pos ts i ht];exact Array.mem_toList.mpr (Array.getElem_mem ht),rfl⟩

theorem same_index {fs ts : Array Frame} (H:SameCenters fs ts) (i : Nat) (hi:i<fs.size) :
    mapIndex origin fs ts i=i := by
  have ht:i<ts.size:=by simpa [←H.size] using hi
  have he:=centerIndex_complete H.uniqueTarget ht (H.center i hi).symm
  rw [centerIndex_hash H.uniqueTarget] at he
  unfold mapIndex reindex
  rw [if_pos hi,origin_shift,he]
  rfl

theorem same_hash {fs ts : Array Frame} (H:SameCenters fs ts) (x:Vec) :
    (fromFrames fs).index.get? x=(fromFrames ts).index.get? x := by
  rw [←centerIndex_hash H.uniqueSource,←centerIndex_hash H.uniqueTarget]
  cases he:centerIndex (fromFrames fs).rows x with
  | some i=>
    have M:=centerIndex_sound he
    have ht:i<ts.size:=by simpa [←H.size] using M.1
    exact (centerIndex_complete H.uniqueTarget ht ((H.center i M.1).symm.trans M.2)).symm
  | none=>
    cases hf:centerIndex (fromFrames ts).rows x with
    | none=>rfl
    | some j=>
      have M:=centerIndex_sound hf
      have hs:j<fs.size:=by simpa [H.size] using M.1
      have Hc:=centerIndex_complete H.uniqueSource hs ((H.center j hs).trans M.2)
      rw [he] at Hc
      contradiction

def offset (fs ts : Array Frame) (i:Nat) := mapOffset origin fs ts i

theorem step_gauge_some {fs ts:Array Frame} (H:SameCenters fs ts) {p d q a:Nat}
    (hs:Game.step (fullG fs) p d=some (q,a)) :
    Game.step (fullG ts) p (heading (offset fs ts) p d)=some (q,heading (offset fs ts) q a) := by
  obtain ⟨hp,_,hq,_,_,_⟩:=full_step_semantics hs
  have E:=chart_step (embedding H) hs
  rw [same_index H p hp,same_index H q hq] at E
  exact E

theorem step_gauge {fs ts:Array Frame} (H:SameCenters fs ts) {p d : Nat}
    (hp:p<fs.size) (hd:d<4) :
    Game.step (fullG ts) p (heading (offset fs ts) p d)=
      (Game.step (fullG fs) p d).map (fun (q,a)=>(q,heading (offset fs ts) q a)) := by
  cases hs:Game.step (fullG fs) p d with
  | some z=>
    rcases z with ⟨q,a⟩
    exact step_gauge_some H hs
  | none =>
    cases ht:Game.step (fullG ts) p (heading (offset fs ts) p d) with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,a⟩
      have E:=embedding H
      have hpf:=chart_frame E hp
      have hpt:p<ts.size:=by simpa [←H.size] using hp
      rw [same_index H p hp] at hpf
      obtain ⟨_,_,hgauge⟩:=hpf
      let j:=mapGauge origin fs ts p
      have hD:heading (offset fs ts) p d=inverseGauge j false d:=by
        unfold offset mapOffset
        exact (inverseGauge_factor j false hd).symm
      have ht':(fromFrames ts).index.get? ((neighborsOf ts[p]!)[heading (offset fs ts) p d]!)=some q:=(full_step_semantics ht).2.2.2.2.1
      rw [hD,hgauge,gauge_neighbor_shift _ _ _ _ hd,origin_shift,←same_hash H] at ht'
      have hl:=row_link_lookup fs p hp hd
      rw [row_neighbors_eq fs p hp,ht'] at hl
      have hp':p<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hp
      simp only [Game.step,Array.getElem?_eq_getElem hp',bind,Option.bind] at hs
      rw [←getElem!_pos (fullG fs).rows p hp'] at hs
      rw [full_rows] at hs
      rw [hl] at hs
      contradiction

end HyperbolicBugma.CanonicalGaugeGeometry
