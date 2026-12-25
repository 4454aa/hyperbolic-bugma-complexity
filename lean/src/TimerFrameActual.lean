import TimerFramePose
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths
set_option maxHeartbeats 1000000

theorem framePose_step_actual {n p h q td : Nat} {F : Frame} (hf : gramValid F=true) (ho : det F=Phi.one)
    (P : FramePose n F p h) (d : Fin 4)
    (hs : step (timerInitialGeometry n) p ((h+d.val)%4)=some (q,td)) :
    FramePose n (nextFrame F d.val) q ((td+4-d.val)%4) := by
  have hb:=periodic_step_bounds hs
  have hs' : step (atlasG (pFrames n)) p ((h+d.val)%4)=some (q,td):=hs
  obtain ⟨hp,hd,hq,htd,hlink,hcenter⟩:=atlas_step_semantics hs'
  have H := framePose_ports P d
  rw [H] at hlink
  have hm := (periodic_atlas_index n (nextFrame F d.val).c0).mp (by
    change ((fromFrames (pFrames n)).index.get? (nextFrame F d.val).c0).isSome=true
    rw [hlink];rfl)
  obtain ⟨r,k,R⟩:=framePose_exists (nextFrame_gram F d hf) (nextFrame_det F d ho) hm
  have hC:=(indexed_center hlink).2.1
  have he:=array_center_inj (pFrames_nodup n) hq R.1 (hC.trans (framePose_center R).symm)
  subst r
  obtain ⟨td',ht,he'⟩:=framePose_step P d R
  have eqtd:=congrArg Prod.snd (Option.some.inj (hs.symm.trans ht))
  change td=td' at eqtd
  rw [eqtd,he']
  exact R
end HyperbolicBugma.GlobalTransport
