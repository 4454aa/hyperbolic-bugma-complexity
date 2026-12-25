import TimerFrameActual
import TimerFrameFast
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
set_option maxHeartbeats 1000000
theorem framePose_step_mem {n p h q td : Nat} {F : Frame} (P : FramePose n F p h) (d : Fin 4)
    (hs : step (timerInitialGeometry n) p ((h+d.val)%4)=some (q,td)) :
    (nextFrame F d.val).c0∈periodicMap n := by
  obtain ⟨_,_,_,_,hlink,_⟩:=atlas_step_semantics (show step (atlasG (pFrames n)) p ((h+d.val)%4)=some (q,td) from hs)
  rw [framePose_ports P d] at hlink
  apply (periodic_atlas_index n _).mp
  change ((fromFrames (pFrames n)).index.get? (nextFrame F d.val).c0).isSome=true
  rw [hlink];rfl

theorem framePose_step_missing {n p h : Nat} {F : Frame} (P : FramePose n F p h) (d : Fin 4)
    (hm : (nextFrame F d.val).c0∉periodicMap n) :
    step (timerInitialGeometry n) p ((h+d.val)%4)=none := by
  cases hs : step (timerInitialGeometry n) p ((h+d.val)%4) with
  | none=>rfl
  | some z=>obtain ⟨q,td⟩:=z;exact False.elim (hm (framePose_step_mem P d hs))

theorem framePose_step_exists {n p h : Nat} {F : Frame} (hf : gramValid F=true) (ho : det F=Phi.one)
    (P : FramePose n F p h) (d : Fin 4) (hm : (nextFrame F d.val).c0∈periodicMap n) :
    ∃ q td,step (timerInitialGeometry n) p ((h+d.val)%4)=some (q,td) ∧
      FramePose n (nextFrame F d.val) q ((td+4-d.val)%4) := by
  obtain ⟨q,nh,Q⟩:=framePose_exists (nextFrame_gram F d hf) (nextFrame_det F d ho) hm
  obtain ⟨td,hs,he⟩:=framePose_step P d Q
  exact ⟨q,td,hs,he.symm ▸ Q⟩

theorem framePose_forward_exists {n p h : Nat} {F : Frame} (hf : gramValid F=true) (ho : det F=Phi.one)
    (P : FramePose n F p h) (hm : (nextFrame F 0).c0∈periodicMap n) :
    ∃ q td,step (timerInitialGeometry n) p h=some (q,td) ∧ FramePose n (nextFrame F 0) q td := by
  obtain ⟨q,td,hs,H⟩:=framePose_step_exists hf ho P 0 hm
  have hh:=framePose_bound P
  have ht : td<4 := (periodic_step_bounds hs).2.2.2
  have he : (td+4-(0:Fin 4).val)%4=td := by simp;omega
  rw [he] at H
  exact ⟨q,td,by simpa [Nat.mod_eq_of_lt hh] using hs,H⟩

theorem framePose_forward_missing {n p h : Nat} {F : Frame} (P : FramePose n F p h)
    (hm : (nextFrame F 0).c0∉periodicMap n) : step (timerInitialGeometry n) p h=none := by
  simpa [Nat.mod_eq_of_lt (framePose_bound P)] using framePose_step_missing P 0 hm

end HyperbolicBugma.GlobalTransport
