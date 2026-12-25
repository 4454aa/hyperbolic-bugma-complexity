import OuterStepCore
import OuterCases
import ForwardEnemyCore
import ActionProjectCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.RawCarrier
open HyperbolicBugma.LateralSettlement
set_option maxHeartbeats 2000000

/-- Exact local goal-index identification from a certified periodic frame. -/
theorem outer_center_index {n p h e : Nat} {F : Frame} {x : Vec}
    (P : FramePose n F p h) (he : e<(pFrames n).size)
    (hx : (pFrames n)[e]!.c0=x) (hF : F.c0=x) : p=e :=
  array_center_inj (pFrames_nodup n) P.1 he ((framePose_center P).trans (hF.trans hx.symm))

theorem outer_phantom_impossible {n p h a ah e v : Nat} {F : Frame}
    (P : FramePose n F p h)
    (A : FramePose n (nextFrame F 0) a ah)
    (hAhead : step (timerInitialGeometry n) p h=some (a,ah))
    (he : e<(pFrames n).size) (hv : v<(pFrames n).size)
    (heC : (pFrames n)[e]!.c0=goalCells[0]!) (hvC : (pFrames n)[v]!.c0=goalCells[1]!)
    (hpFar : p≠e ∧ p≠v) (haFar : a≠e ∧ a≠v)
    (H : (nextFrame F 0).c0∉periodicMap n ∨ ¬goalFree F.c0 ∨ ¬goalFree (nextFrame F 0).c0) :
    False := by
  have hAM : (nextFrame F 0).c0∈periodicMap n := by
    apply framePose_step_mem P (0:Fin 4)
    simpa [Nat.mod_eq_of_lt (framePose_bound P)] using hAhead
  rcases H with H|H|H
  · exact H hAM
  · exact H ⟨fun he'=>hpFar.1 (outer_center_index P he heC he'),
      fun hv'=>hpFar.2 (outer_center_index P hv hvC hv')⟩
  · exact H ⟨fun he'=>haFar.1 (outer_center_index A he heC he'),
      fun hv'=>haFar.2 (outer_center_index A hv hvC hv')⟩

theorem outer_missing_blocked {n p h a ah : Nat} {F : Frame} {s t : State}
    (C : Carrier (timerInitialGeometry n) s p h a ah)
    (P : FramePose n F p h) (d : Fin 4)
    (H : (nextFrame F d.val).c0∉periodicMap n)
    (ht : transition (timerInitialGeometry n) s d.val=.ok (some t)) : False := by
  have hs:=framePose_step_missing P d H
  rw [raw_blocked_stable C d.isLt hs] at ht
  simp at ht

theorem outer_forward_blocked {n p h a ah e eh v vh : Nat} {F : Frame} {s t : State}
    (C : Carrier (timerInitialGeometry n) s p h a ah)
    (G : Sentinel (timerInitialGeometry n) s e eh v vh)
    (hf : gramValid (nextFrame F 0)=true) (ho : det (nextFrame F 0)=Phi.one)
    (A : FramePose n (nextFrame F 0) a ah)
    (he : e<(pFrames n).size) (heC : (pFrames n)[e]!.c0=goalCells[0]!)
    (heOpen : goalCells[0]!∈periodicMap n)
    (H : (nextFrame (nextFrame F 0) 0).c0∉periodicMap n ∨
      (nextFrame (nextFrame F 0) 0).c0=goalCells[0]!)
    (ht : transition (timerInitialGeometry n) s 0=.ok (some t)) : False := by
  rcases H with H|H
  · have hs:=framePose_forward_missing A H
    rw [transition_raw,raw_forward_blocked C hs] at ht
    simp [Except.map,Option.map] at ht
  · have hM : (nextFrame (nextFrame F 0) 0).c0∈periodicMap n:=H.symm ▸ heOpen
    obtain ⟨b,bh,hs,B⟩:=framePose_forward_exists hf ho A hM
    have h:=outer_center_index B he heC H
    subst b
    rw [forward_into_enemy_blocked C G hs] at ht
    simp at ht

theorem outer_no_target_notUseful {n p h a ah e eh v vh : Nat} {F : Frame}
    {s t : State} {R : Nat→Prop}
    (C : Carrier (timerInitialGeometry n) s p h a ah)
    (G : Sentinel (timerInitialGeometry n) s e eh v vh)
    (HB : HaloBoard R s p a e v)
    (L : StepLaws (timerInitialGeometry n))
    (hf : gramValid F=true) (ho : det F=Phi.one)
    (P : FramePose n F p h) (d : Fin 4) (hd : d.val≠0)
    (Hq : worldFree (parkedN n) (nextFrame F d.val).c0)
    (Hb : (nextFrame (nextFrame F d.val) 0).c0∉periodicMap n)
    (Hclear : ∀ j<(pFrames n).size,worldFree (parkedN n) (pFrames n)[j]!.c0→R j)
    (hpFar : p≠e ∧ p≠v)
    (ht : transition (timerInitialGeometry n) s d.val=.ok (some t))
    (hu : t.status=0 ∨ t.status=1) : False := by
  let g:=timerInitialGeometry n
  cases hs : step g p ((h+d.val)%4) with
  | none=>rw [raw_blocked_stable C d.isLt hs] at ht;simp at ht
  | some z=>
    obtain ⟨q,td⟩:=z
    have Q:=framePose_step_actual hf ho P d hs
    have hc := Hclear q Q.1 (by rw [framePose_center Q];exact Hq)
    have hqp:=Ne.symm (L.noLoop _ _ _ _ hs)
    have hqa : q≠a := by
      intro he;subst q
      have he:=L.injectPorts p ((h+d.val)%4) h a td ah (by omega) C.headingBound hs C.stepAhead
      have hB:=d.isLt;have hh:=C.headingBound;omega
    have hb:=framePose_forward_missing Q Hb
    rw [no_target_dead C G d.isLt hd hs (HB.empty q hc hqp hqa) (HB.bound q hc) hb hpFar (HB.remote q hc)] at ht
    simp only [Except.ok.injEq,Option.some.injEq] at ht
    subst t
    change (2:Nat)=0 ∨ (2:Nat)=1 at hu
    omega
end HyperbolicBugma.GlobalTransport
