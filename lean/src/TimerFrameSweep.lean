import TimerFrameFast
import SideContactsCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra HyperbolicBugma.GoalSpur
set_option maxHeartbeats 1000000

theorem framePose_sweep_point {n p h : Nat} {F : Frame} (P : FramePose n F p h)
    (d : Fin 4) (hd : d.val%2=1) (v : Vec) :
    baseTransform (periodicAtlas n).rows[p]! ((h+d.val)%4) h v=
      baseTransform (getRow [] 0 F) d.val 0 v := by
  obtain ⟨hp,j,hj,hh⟩:=P
  have hs := gauge_sweep_base unitFrame F (getRow [] 0 F) (periodicAtlas n).rows[p]! j false d (0:Fin 4)
    (frameOf_row_exact _ _ _) (by
      change frameOf (fromFrames (pFrames n)).rows[p]! = _
      rw [fastRow_at _ _ hp,frameOf_fastRow,compose_unit_left,hj]
      rfl) (by simpa using hd) v
  rw [shift_unit] at hs
  have he : inverseGauge j false 0=h := by rw [hh];rfl
  have he' : inverseGauge j false d.val=(h+d.val)%4 := by
    rw [hh]
    have hjB:=j.isLt
    have hdB:=d.isLt
    simp [inverseGauge,unshiftPort]
    omega
  change baseTransform (periodicAtlas n).rows[p]! (inverseGauge j false d.val) (inverseGauge j false 0) v=_ at hs
  rwa [he',he] at hs

theorem framePose_swept_cells {n p h q nh a ah : Nat} {F : Frame}
    (P : FramePose n F p h) (A0 : FramePose n (nextFrame F 0) a ah)
    (d : Fin 4) (hd : d.val%2=1) (Q : FramePose n (nextFrame F d.val) q nh)
    (H : ∀ x∈sideContacts F d.val,x∈periodicMap n ∧ (x=(nextFrame F 0).c0 ∨ x≠(nextFrame F d.val).c0)) :
    (eventsAt (timerInitialGeometry n).rows p ((h+d.val)%4) h).any (blocked a q)=false := by
  apply List.any_eq_false.mpr
  intro ev hm
  have ht : ev.cell∈(eventsAt (timerInitialGeometry n).rows p ((h+d.val)%4) h).map Event.cell:=List.mem_map.mpr ⟨ev,hm,rfl⟩
  rw [events_cells] at ht
  obtain ⟨E,hE,he⟩:=List.mem_map.mp ht
  have hx := H _ (List.mem_map.mpr ⟨E,hE,rfl⟩)
  have hEq:=framePose_sweep_point P d hd E.center
  change centerIndex (periodicAtlas n).rows (baseTransform (periodicAtlas n).rows[p]! ((h+d.val)%4) h E.center)=ev.cell at he
  rw [hEq] at he
  have hfind : ((periodicAtlas n).index.get? (baseTransform (getRow [] 0 F) d.val 0 E.center)).isSome=true :=
    (periodic_atlas_index n _).mpr hx.1
  cases hi : (periodicAtlas n).index.get? (baseTransform (getRow [] 0 F) d.val 0 E.center) with
  | none=>rw [hi] at hfind;contradiction
  | some j=>
    have hi' : (fromFrames (pFrames n)).index.get? (baseTransform (getRow [] 0 F) d.val 0 E.center)=some j:=hi
    obtain ⟨hj,hjc,_⟩:=indexed_center hi'
    have hc:=(centerIndex_complete (pFrames_nodup n) hj hjc)
    change centerIndex (periodicAtlas n).rows (baseTransform (getRow [] 0 F) d.val 0 E.center)=some j at hc
    rw [hc] at he
    simp only [blocked,←he]
    rcases hx.2 with hA|hQ
    · have hja : j=a := array_center_inj (pFrames_nodup n) hj A0.1 (hjc.trans (hA.trans (framePose_center A0).symm))
      simp [hja]
    · have hjq : j≠q := by intro he';subst j;exact hQ (hjc.symm.trans (framePose_center Q))
      simp [hjq]

theorem framePose_lateral_fast {n p h a ah q nh b bh : Nat} {F : Frame} (P : FramePose n F p h)
    (A0 : FramePose n (nextFrame F 0) a ah) (d : Fin 4) (hd : d.val%2=1)
    (Q : FramePose n (nextFrame F d.val) q nh)
    (B : FramePose n (nextFrame (nextFrame F d.val) 0) b bh)
    (H : ∀ x∈sideContacts F d.val,x∈periodicMap n ∧ (x=(nextFrame F 0).c0 ∨ x≠(nextFrame F d.val).c0)) :
    poseStep (timerInitialGeometry n) p h d.val=some (q,nh) := by
  have ha:=framePose_forward P A0
  obtain ⟨td,hq,ht⟩:=framePose_step P d Q
  have hb:=framePose_forward Q B
  have Hsafe:=framePose_swept_cells P A0 d hd Q H
  rw [poseStep_known ha hq,ht,hb]
  simp [Hsafe]

end HyperbolicBugma.GlobalTransport
