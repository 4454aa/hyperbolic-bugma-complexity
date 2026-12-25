import TimerFrameSweep
import TimerFrameActual
import ActionFootprintCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.StraightFrames HyperbolicBugma.RayPaths HyperbolicBugma.CarrierProjection
open HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra HyperbolicBugma.GoalSpur
set_option maxHeartbeats 1000000

def worldFootprint (F : Frame) (d : Fin 4) : List Vec :=
  let Q:=nextFrame F d.val
  let B:=nextFrame Q 0
  [F.c0,(nextFrame F 0).c0,Q.c0,B.c0,(nextFrame B 0).c0]++
    (if d.val%2=1 then sideContacts F d.val else [])

theorem framePose_actual_forward {n p h q td : Nat} {F : Frame}
    (hf : gramValid F=true) (ho : det F=Phi.one) (P : FramePose n F p h)
    (hs : step (timerInitialGeometry n) p h=some (q,td)) :
    FramePose n (nextFrame F 0) q td := by
  have hh:=framePose_bound P
  have hs' : step (timerInitialGeometry n) p ((h+(0:Fin 4).val)%4)=some (q,td) := by simpa [Nat.mod_eq_of_lt hh] using hs
  have H:=framePose_step_actual hf ho P 0 hs'
  have hd := (periodic_step_bounds hs).2.2.2
  have he : (td+4-(0:Fin 4).val)%4=td := by simp;omega
  rwa [he] at H

theorem world_contact_point {n p h j : Nat} {F : Frame} (P : FramePose n F p h)
    (d : Fin 4) (hd : d.val%2=1) {ev : Event}
    (he : ev∈eventsAt (timerInitialGeometry n).rows p ((h+d.val)%4) h) (hj : ev.cell=some j) :
    j<(pFrames n).size ∧ (pFrames n)[j]!.c0∈sideContacts F d.val := by
  have hm : some j∈(eventsAt (timerInitialGeometry n).rows p ((h+d.val)%4) h).map Event.cell :=
    List.mem_map.mpr ⟨ev,he,hj⟩
  rw [events_cells] at hm
  obtain ⟨E,hE,hEq⟩:=List.mem_map.mp hm
  change centerIndex (periodicAtlas n).rows (baseTransform (periodicAtlas n).rows[p]! ((h+d.val)%4) h E.center)=some j at hEq
  rw [framePose_sweep_point P d hd] at hEq
  obtain ⟨hjB,hjc⟩:=centerIndex_sound hEq
  exact ⟨hjB,List.mem_map.mpr ⟨E,hE,hjc.symm⟩⟩

/-- All exact read and possible write cells of a direction are contained
in the small world certificate, for every n and every atlas gauge. -/
theorem world_footprint_actual {n p h j : Nat} {F : Frame}
    (hf : gramValid F=true) (ho : det F=Phi.one) (P : FramePose n F p h) (d : Fin 4)
    (hj : j∈actionFootprint (timerInitialGeometry n) p h d.val) :
    j<(pFrames n).size ∧ (pFrames n)[j]!.c0∈worldFootprint F d := by
  let g:=timerInitialGeometry n
  have hQG:=nextFrame_gram F d hf
  have hQD:=nextFrame_det F d ho
  have hBG:=nextFrame_gram (nextFrame F d.val) (0:Fin 4) hQG
  have hBD:=nextFrame_det (nextFrame F d.val) (0:Fin 4) hQD
  have H0 (q : Nat) (H : FramePose n F q h) : q<(pFrames n).size ∧ (pFrames n)[q]!.c0∈worldFootprint F d :=
    ⟨H.1,by rw [framePose_center H];simp [worldFootprint]⟩
  have H1 {q td : Nat} (hs : step g p h=some (q,td)) :
      q<(pFrames n).size ∧ (pFrames n)[q]!.c0∈worldFootprint F d := by
    have H:=framePose_actual_forward hf ho P hs
    exact ⟨H.1,by rw [framePose_center H];simp [worldFootprint]⟩
  have chain {q td : Nat} (hs : step g p ((h+d.val)%4)=some (q,td))
      (hm : j=q ∨ j∈(step g q ((td+4-d.val)%4)).toList.flatMap
        (fun (b,bh)=>[b]++(step g b bh).toList.map Prod.fst)) :
      j<(pFrames n).size ∧ (pFrames n)[j]!.c0∈worldFootprint F d := by
    have Q:=framePose_step_actual hf ho P d hs
    rcases hm with rfl|hm
    · exact ⟨Q.1,by rw [framePose_center Q];simp [worldFootprint]⟩
    · obtain ⟨⟨b,bh⟩,hb,hm⟩:=List.mem_flatMap.mp hm
      have hb' : step g q ((td+4-d.val)%4)=some (b,bh):=by simpa using hb
      have B:=framePose_actual_forward hQG hQD Q hb'
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|hm
      · exact ⟨B.1,by rw [framePose_center B];simp [worldFootprint]⟩
      · obtain ⟨⟨r,rh⟩,hr,he⟩:=List.mem_map.mp hm
        simp only [Prod.fst] at he;subst j
        have hr' : step g b bh=some (r,rh):=by simpa using hr
        have R:=framePose_actual_forward hBG hBD B hr'
        exact ⟨R.1,by rw [framePose_center R];simp [worldFootprint]⟩
  simp only [actionFootprint,List.mem_cons,List.mem_append] at hj
  rcases hj with (rfl|ha)|hm
  · exact H0 _ P
  · obtain ⟨⟨q,td⟩,hQ,he⟩:=List.mem_map.mp ha
    simp only [Prod.fst] at he;subst j
    exact H1 (by simpa using hQ)
  · by_cases hd0 : d.val=0
    · have hd' : d=0:=Fin.ext hd0
      subst d
      simp only [if_true,stepFootprint] at hm
      obtain ⟨⟨q,td⟩,hQ,hM⟩:=List.mem_flatMap.mp hm
      have hs : step g p h=some (q,td):=by simpa using hQ
      have hh:=framePose_bound P
      have ht : step g p ((h+(0:Fin 4).val)%4)=some (q,td):=by simpa [Nat.mod_eq_of_lt hh] using hs
      have tdB := (periodic_step_bounds ht).2.2.2
      have he : (td+4-(0:Fin 4).val)%4=td := by simp;omega
      apply chain ht
      rw [he]
      simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] using hM
    · simp only [hd0,if_false] at hm
      change j∈movedFootprint g p h d.val at hm
      unfold movedFootprint at hm
      dsimp only at hm
      cases hs : step g p ((h+d.val)%4) with
      | none=>simp [hs] at hm
      | some w=>
        obtain ⟨q,td⟩:=w
        simp only [hs,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with hM|hm
        · exact chain hs hM
        · by_cases hd : d.val%2=1
          · simp only [hd,if_true] at hm
            obtain ⟨ev,he,hj⟩:=List.mem_filterMap.mp hm
            obtain ⟨hjB,hjc⟩:=world_contact_point P d hd he hj
            exact ⟨hjB,by simp [worldFootprint,hd,hjc]⟩
          · simp [hd] at hm
end HyperbolicBugma.GlobalTransport
