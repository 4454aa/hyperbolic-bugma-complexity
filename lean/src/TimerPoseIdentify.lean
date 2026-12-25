import TimerFramePose
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths

theorem framePose_identify {n p h a ah : Nat} {F : Frame} (hg : gramValid F=true) (ho : det F=Phi.one)
    (hs : step (timerInitialGeometry n) p h=some (a,ah))
    (hpC : (pFrames n)[p]!.c0=F.c0)
    (haC : (pFrames n)[a]!.c0=(nextFrame F 0).c0) : FramePose n F p h := by
  obtain ⟨hp,hh,ha,_⟩:=periodic_step_bounds hs
  obtain ⟨j,hj⟩:=same_center_rotation F (pFrames n)[p]! hg (periodic_frame_gram_at hp)
    hpC.symm ho (periodic_orientation_at hp)
  have hs' : step (atlasG (pFrames n)) p h=some (a,ah):=hs
  have hc:=(atlas_step_semantics hs').2.2.2.2.2
  rw [hj,neighboring_ports_rotate F j ⟨h,hh⟩] at hc
  have he:=neighbor_injective F hg (shiftPort ⟨h,hh⟩ j) 0 (hc.symm.trans haC)
  have he' : (⟨h,hh⟩ : Fin 4)=unshiftPort 0 j := by
    rw [←he,unshift_left]
  exact ⟨hp,j,hj,congrArg Fin.val he'⟩

theorem framePose_unique {n p h q k : Nat} {F : Frame} (hg : gramValid F=true)
    (A : FramePose n F p h) (B : FramePose n F q k) : p=q ∧ h=k := by
  have hp:=array_center_inj (pFrames_nodup n) A.1 B.1 ((framePose_center A).trans (framePose_center B).symm)
  subst q
  have hH:=framePose_ports A (0:Fin 4)
  have hK:=framePose_ports B (0:Fin 4)
  have hh:=framePose_bound A
  have hk:=framePose_bound B
  simp [Nat.mod_eq_of_lt hh] at hH
  simp [Nat.mod_eq_of_lt hk] at hK
  rw [←List.getElem!_eq_getElem?_getD] at hH hK
  rw [neighbor_index _ ⟨h,hh⟩] at hH
  rw [neighbor_index _ ⟨k,hk⟩] at hK
  exact ⟨rfl,congrArg Fin.val (neighbor_injective _ (periodic_frame_gram_at A.1) ⟨h,hh⟩ ⟨k,hk⟩ (hH.trans hK.symm))⟩
end HyperbolicBugma.GlobalTransport
