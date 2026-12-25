import OuterNonliveCore
import WorldFootprint
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
set_option maxHeartbeats 2000000

/-- The exact enemy index is the target of the selected geometric action. -/
theorem outer_attack_geometry {n p h e : Nat} {F : Frame}
    (hf : gramValid F=true) (ho : det F=Phi.one)
    (P : FramePose n F p h) (d : Fin 4)
    (he : e<(pFrames n).size) (heC : (pFrames n)[e]!.c0=goalCells[0]!)
    (heOpen : goalCells[0]!∈periodicMap n)
    (H : (nextFrame F d.val).c0=goalCells[0]!) :
    ∃ td,step (timerInitialGeometry n) p ((h+d.val)%4)=some (e,td) := by
  have hM : (nextFrame F d.val).c0∈periodicMap n:=H.symm ▸ heOpen
  obtain ⟨q,td,hs,Q⟩:=framePose_step_exists hf ho P d hM
  have he':=outer_center_index Q he heC H
  exact ⟨td,he' ▸ hs⟩

/-- A forward-carrier action's entire next scan is either empty in the
world or ends at the enemy; the relaxed pose is exactly its real next
carrier position. No state/stock assumptions are required for this
geometric implication. -/
theorem outer_forward_geometry {n p h a ah e : Nat} {F : Frame}
    (P : FramePose n F p h) (A : FramePose n (nextFrame F 0) a ah)
    (hAG : gramValid (nextFrame F 0)=true) (hAD : det (nextFrame F 0)=Phi.one)
    (he : e<(pFrames n).size) (heC : (pFrames n)[e]!.c0=goalCells[0]!)
    (Hmem : (nextFrame (nextFrame F 0) 0).c0∈periodicMap n)
    (Hb : worldFree (parkedN n) (nextFrame (nextFrame F 0) 0).c0)
    (Hstop : worldFree (parkedN n) (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0 ∨
      (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0=goalCells[0]!) :
    ∃ b bh,step (timerInitialGeometry n) a ah=some (b,bh) ∧
      poseStep (timerInitialGeometry n) p h 0=some (a,ah) ∧
      b<(pFrames n).size ∧ worldFree (parkedN n) (pFrames n)[b]!.c0 ∧
      ∀ j jh,step (timerInitialGeometry n) b bh=some (j,jh)→j=e ∨
        (j<(pFrames n).size ∧ worldFree (parkedN n) (pFrames n)[j]!.c0) := by
  obtain ⟨b,bh,hs,B⟩:=framePose_forward_exists hAG hAD A Hmem
  have hBG:=nextFrame_gram (nextFrame F 0) (0:Fin 4) hAG
  have hBD:=nextFrame_det (nextFrame F 0) (0:Fin 4) hAD
  have hpose:=framePose_axial_fast P A (0:Fin 4) (by decide) A B
  refine ⟨b,bh,hs,hpose,B.1,?_,?_⟩
  · rw [framePose_center B];exact Hb
  · intro j jh hj
    have J:=framePose_actual_forward hBG hBD B hj
    rcases Hstop with H|H
    · exact Or.inr ⟨J.1,by rw [framePose_center J];exact H⟩
    · exact Or.inl (outer_center_index J he heC H)
end HyperbolicBugma.GlobalTransport
