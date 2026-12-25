import CanonicalGaugeGeometry
import ActualInputEvents
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.Periodic
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.GaugeManeuverChart
open HyperbolicBugma.HaloTransport HyperbolicBugma.PushFrame HyperbolicBugma.GlobalTransport
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.ActualInputStep
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem gauge_local_rotation : ∀ j d h : Fin 4,
    compose (dihedralFrame j false) (localFrame (gaugeFace j false d) (gaugeFace j false h)) =
      localFrame d h := by native_decide

theorem base_gauge_rotation (F H : Frame) (r r' : Row) (j : Fin 4) (d h : Facing)
    (hsrc : frameOf r=H) (htgt : frameOf r'=compose (compose F H) (dihedralFrame j false))
    (v : Vec) :
    baseTransform r' (inverseGauge j false d.val) (inverseGauge j false h.val) v =
      shift F (baseTransform r d.val h.val v) := by
  change baseTransform r' (gaugeFace j false d).val (gaugeFace j false h).val v=_
  rw [baseTransform_frame,baseTransform_frame,hsrc,htgt,compose_assoc,gauge_local_rotation,compose_assoc,←shift_compose]

theorem base_gauge {fs ts:Array Frame} (H:SameCenters fs ts) {p d h : Nat}
    (hp:p<fs.size) (hd:d<4) (hh:h<4) (v:Vec) :
    baseTransform (fullG ts).rows[p]! (heading (offset fs ts) p d) (heading (offset fs ts) p h) v =
      baseTransform (fullG fs).rows[p]! d h v := by
  let E:=embedding H
  have hpf:=chart_frame E hp
  rw [same_index H p hp] at hpf
  obtain ⟨hpt,_,hG⟩:=hpf
  have hs:frameOf (fullG fs).rows[p]! =fs[p]!:=by
    change frameOf (fromFrames fs).rows[p]! = _
    rw [fastRow_at _ _ hp,frameOf_fastRow]
  have ht:frameOf (fullG ts).rows[p]! =compose (compose origin fs[p]!) (dihedralFrame (mapGauge origin fs ts p) false):=by
    change frameOf (fromFrames ts).rows[p]! = _
    rw [fastRow_at _ _ hpt,frameOf_fastRow]
    exact hG
  have hD:heading (offset fs ts) p d=inverseGauge (mapGauge origin fs ts p) false d:=by
    unfold offset mapOffset
    rw [inverseGauge_factor _ _ hd]; rfl
  have hH:heading (offset fs ts) p h=inverseGauge (mapGauge origin fs ts p) false h:=by
    unfold offset mapOffset
    rw [inverseGauge_factor _ _ hh]; rfl
  rw [hD,hH]
  have he:=base_gauge_rotation origin fs[p]! (fullG fs).rows[p]! (fullG ts).rows[p]! (mapGauge origin fs ts p) ⟨d,hd⟩ ⟨h,hh⟩ hs ht v
  rw [origin_shift] at he
  exact he

theorem same_centerIndex {fs ts:Array Frame} (H:SameCenters fs ts) (c:Vec) :
    centerIndex (fullG fs).rows c=centerIndex (fullG ts).rows c := by
  change centerIndex (fromFrames fs).rows c=centerIndex (fromFrames ts).rows c
  rw [centerIndex_hash H.uniqueSource,centerIndex_hash H.uniqueTarget,same_hash H]

theorem raw_contact_gauge {fs ts:Array Frame} (H:SameCenters fs ts) {p d h:Nat}
    (hp:p<fs.size) (hd:d<4) (hh:h<4) (e:CanonicalEvent) :
    (let c:=baseTransform (fullG ts).rows[p]! (heading (offset fs ts) p d) (heading (offset fs ts) p h) e.center;
      (⟨e,c,centerIndex (fullG ts).rows c⟩ : Contact)) =
    (let c:=baseTransform (fullG fs).rows[p]! d h e.center;
      (⟨e,c,centerIndex (fullG fs).rows c⟩ : Contact)) := by
  dsimp only
  rw [base_gauge H hp hd hh,←same_centerIndex H]

theorem predecessor_port_gauge {fs ts:Array Frame} (H:SameCenters fs ts) {q a : Nat}
    (hq:q<fs.size) {x:Vec}
    (he:(neighborsOf fs[q]!).findIdx? (fun v=>v==x)=some a) :
    (neighborsOf ts[q]!).findIdx? (fun v=>v==x)=some (heading (offset fs ts) q a) := by
  obtain ⟨ha,hx,_⟩:=List.findIdx?_eq_some_iff_getElem.mp he
  have ha':a<4:=by simpa [neighborsOf] using ha
  have hax:(neighborsOf fs[q]!)[a]! =x:=by
    rw [getElem!_pos (neighborsOf fs[q]!) a ha]
    exact beq_iff_eq.mp hx
  have hqF:=chart_frame (embedding H) hq
  rw [same_index H q hq] at hqF
  obtain ⟨hqt,_,hG⟩:=hqF
  have hA:heading (offset fs ts) q a=inverseGauge (mapGauge origin fs ts q) false a:=by
    unfold offset mapOffset
    rw [inverseGauge_factor _ _ ha']; rfl
  have hback:(neighborsOf ts[q]!)[heading (offset fs ts) q a]! =x:=by
    rw [hA,hG,gauge_neighbor_shift _ _ _ _ ha',origin_shift,hax]
  exact neighbor_find_unique ts[q]! (H.targetGram _ hqt) (by unfold HyperbolicBugma.PushFrame.heading;omega) hback

end HyperbolicBugma.CanonicalGaugeGeometry
