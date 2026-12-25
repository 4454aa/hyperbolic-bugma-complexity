import TimerFootprintCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- The atlas gauge of a pose is a cyclic rotation of the physical
oriented frame. The externally meaningful direction zero points to
its carried cell; no canonical gauge is chosen in the certificate. -/
def FramePose (n : Nat) (F : Frame) (p h : Nat) : Prop :=
  p<(pFrames n).size ∧ ∃ j : Fin 4,(pFrames n)[p]! =compose F (rotationFrame j) ∧
    h=(unshiftPort 0 j).val

theorem framePose_center {n p h : Nat} {F : Frame} (H : FramePose n F p h) :
    (pFrames n)[p]!.c0=F.c0 := by
  obtain ⟨hp,j,hj,hh⟩:=H
  rw [hj]
  change shift F (rotationFrame j).c0=F.c0
  rw [rotation_center j]
  exact congrArg Frame.c0 (compose_unit_right F)

theorem framePose_bound {n p h : Nat} {F : Frame} (H : FramePose n F p h) : h<4 := by
  obtain ⟨_,j,_,rfl⟩:=H
  exact (unshiftPort 0 j).isLt

theorem framePose_exists {n : Nat} {F : Frame} (hg : gramValid F=true) (ho : det F=Phi.one)
    (hm : F.c0∈periodicMap n) : ∃ p h,FramePose n F p h := by
  have H:=(periodic_atlas_index n F.c0).mpr hm
  cases he : (periodicAtlas n).index.get? F.c0 with
  | none=>rw [he] at H; contradiction
  | some p=>
    have he' : (fromFrames (pFrames n)).index.get? F.c0=some p:=he
    obtain ⟨hp,hc,_⟩:=indexed_center he'
    obtain ⟨j,hj⟩:=same_center_rotation F (pFrames n)[p]! hg (periodic_frame_gram_at hp)
      hc.symm ho (periodic_orientation_at hp)
    exact ⟨p,(unshiftPort 0 j).val,hp,j,hj,rfl⟩

theorem framePose_ports {n p h : Nat} {F : Frame} (H : FramePose n F p h) (d : Fin 4) :
    (neighborsOf (pFrames n)[p]!)[(h+d.val)%4]! = (nextFrame F d.val).c0 := by
  obtain ⟨hp,j,hj,hh⟩:=H
  let D : Fin 4:=⟨(h+d.val)%4,by omega⟩
  have he : shiftPort D j=d := by
    apply Fin.ext
    have hjB:=j.isLt
    have hdB:=d.isLt
    simp [D,shiftPort,hh,unshiftPort]
    omega
  change (neighborsOf (pFrames n)[p]!)[D.val]! = _
  rw [neighbor_index _ D,hj,neighboring_ports_rotate,he]

theorem framePose_step {n p h q nh : Nat} {F : Frame} (H : FramePose n F p h) (d : Fin 4)
    (Q : FramePose n (nextFrame F d.val) q nh) :
    ∃ td,step (timerInitialGeometry n) p ((h+d.val)%4)=some (q,td) ∧ (td+4-d.val)%4=nh := by
  obtain ⟨hp,j,hj,hh⟩:=H
  obtain ⟨hq,k,hk,hnh⟩:=Q
  let D : Fin 4:=⟨(h+d.val)%4,by omega⟩
  let B:=unshiftPort (opposite d) k
  have hPC:=framePose_center (show FramePose n F p h from ⟨hp,j,hj,hh⟩)
  have hQC:=framePose_center (show FramePose n (nextFrame F d.val) q nh from ⟨hq,k,hk,hnh⟩)
  have hBack : (neighborsOf (pFrames n)[q]!)[B.val]! = (pFrames n)[p]!.c0 := by
    rw [neighbor_index _ B,hk,neighboring_ports_rotate,unshift_right,next_back,hPC]
  have hAdj:=framePose_ports (show FramePose n F p h from ⟨hp,j,hj,hh⟩) d
  have hm : (pFrames n)[q]!∈(pFrames n).toList := by
    rw [getElem!_pos (pFrames n) q hq]
    exact Array.mem_toList.mpr (Array.getElem_mem hq)
  obtain ⟨z,hz,hzz⟩:=indexed_frame (pFrames_nodup n) hm
  have hzB:=(indexed_center hz).1
  have he:=array_center_inj (pFrames_nodup n) hzB hq (congrArg Frame.c0 hzz)
  subst z
  have hLink : (fromFrames (pFrames n)).index.get? ((neighborsOf (pFrames n)[p]!)[D.val]!)=some q := by
    change (fromFrames (pFrames n)).index.get? ((neighborsOf (pFrames n)[p]!)[(h+d.val)%4]!)=some q
    rw [hAdj,←hQC]
    exact hz
  let td:=(B.val+2)%4
  refine ⟨td,atlas_step_some (pFrames n) (timerInitialGeometry n).sweep hp D.isLt B.isLt hLink
    (periodic_frame_gram_at hq) hBack,?_⟩
  have hdB:=d.isLt
  have hkB:=k.isLt
  simp [td,B,unshiftPort,opposite,hnh]
  omega
end HyperbolicBugma.GlobalTransport
